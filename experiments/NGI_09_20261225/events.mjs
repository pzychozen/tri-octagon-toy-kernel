// Recover decisions and exposure from saved trials, after all policies freeze.
import {readFileSync,writeFileSync} from 'node:fs'
import {gunzipSync} from 'node:zlib'
import {csv,out,interval,load} from './statistics.mjs'
import assert from 'node:assert/strict'
const recover=[],comparisons=[],example=[],age=[],timing=[],history=[]
const clip=x=>Math.round(x*1e6)/1e6
const ref=new Map()
for(const world of ['constant','surprise','early','late','return','relay']){
 const {all,size}=load(world),p=world==='relay'?'relay':'phase'
 const buffer=gunzipSync(readFileSync(out+'/'+world+'.csv.gz')).toString('utf8')
 const rows=buffer.trimEnd().split('\n'),header=rows.shift().split(',')
 assert.equal(rows.length,size*256*Object.keys(all).length)
 const series=Array.from({length:size},()=>({}))
 const changes={}
 let against=0
 for(const line of rows){
   const a=line.split(',')
   assert.equal(a.length,header.length)
   const h=+a[0],t=+a[1],s=+a[2],m=a[3]
   const cut=+a[4],back=+a[5],rate=+a[6],cmd=+a[12],improve=+a[21],keep=+a[22]
   const pred=+a[24],alarm=+a[25],pay=+a[26],action=+a[28],success=+a[29],resid=+a[30],after=+a[31]
   const x=(2*pred-1)*action*cmd
   assert.equal(action===1?improve:keep,success)
   assert.equal(a[27]==='',!pay)
   assert.equal(+a[33],+(improve!==keep&&!success))
   assert(Math.abs(success-pred-resid)<1e-8)
   if(m===p){
     const y=action*cmd*(2*success-1)
     assert(Math.abs(after-(7*x+y)/8)<(world==='relay'?.002:1e-8))
   }
   if(world==='constant'||world==='surprise'){
     const key=h+'@'+t+'@'+s+'@'+m
     if(world==='constant')ref.set(key,action+','+pay+','+x.toFixed(8))
     else{
       const before=ref.get(key).split(',').map(Number)
       const row=changes[m]??={method:m,untouched:0,otherDecision:0,otherScore:0,beforeDecision:0,afterN:0,afterDecision:0}
       const changed=+(action!==before[0]||pay!==before[1])
       if(s===-1){row.untouched++;row.otherDecision+=changed;row.otherScore+=+(Math.abs(x-before[2])>1e-7)}
       else if(t<cut)row.beforeDecision+=changed
       else{row.afterN++;row.afterDecision+=changed}
     }
   }
   if(world==='surprise'&&m==='phase'){
     example[h]??={cut,A:[],B:[]}
     example[h][s>0?'A':'B'].push([clip(x),cmd,action,pay,success,clip(pred),clip(resid),alarm,clip(after),+a[33],rate])
   }
   if(s<0)continue
   const seq=series[h][m]??=[]
   assert.equal(seq.length,t)
   seq.push({cut,back,t,rate,x,pay,alarm,bad:+a[33],success})
 }
 if(world==='surprise'){
   comparisons.push(...Object.values(changes))
   const z=changes.phase
   assert(!z.otherDecision&&!z.otherScore&&!z.beforeDecision&&z.untouched===16384)
 }
 for(const m of Object.keys(all)){
   if(m==='follow'||m==='inspect')continue
   for(const type of world==='return'?['first','back']:['first']){
     const times=[]
     const periods=world==='return'?32:48
     for(const [h,z] of series.entries()){
       const arr=z[m]
       const c=type==='first'?arr[0].cut:arr[0].back
       const future=arr.slice(c,c+periods)
       assert.equal(future.length,periods)
       let run=0,time=periods+1
       for(const t of future){
         run=t.x*(t.rate-.5)>1e-12?run+1:0
         if(run===4){time=t.t-c+1;break}
       }
       history.push({world,type,m,h,c,time,censored:+(time>periods)})
       times.push(time)
     }
     const sorted=times.slice().sort((a,b)=>a-b)
     const n=times.length
     recover.push({world,type,m,n,horizon:periods,recovered:times.filter(v=>v<=periods).length,median:(sorted[n/2-1]+sorted[n/2])/2,...interval(times)})
   }
   if(['constant','surprise'].includes(world)&&['phase','uncertain','targeted','frozen'].includes(m)){
     for(let j=-16;j<48;j++){
       const a=series.map(z=>z[m][z[m][0].cut+j])
       const count=f=>a.reduce((x,y)=>x+y[f],0)
       age.push({world,m,j,n:a.length,checked:count('pay'),wrong:count('bad'),surprises:count('alarm'),
        aligned:a.filter(r=>r.x*(r.rate-.5)>1e-10).length})
     }
   }
 }
}
for(const m of ['uncertain','frozen','stale','targeted','periodic','random']){
 const times=k=>history.filter(r=>r.world==='surprise'&&r.m===k).map(r=>r.time)
 const x=times('phase'),y=times(m)
 timing.push({left:'phase',right:m,...interval(x.map((v,i)=>v-y[i]))})
}
csv('recovery',recover);csv('recoveryHistories',history);csv('recoveryDifferences',timing);csv('untouched',comparisons);csv('relative',age)
writeFileSync(out+'/examples.json',JSON.stringify(example)+'\n')
console.log(comparisons.find(r=>r.method==='phase'))
console.table(recover.filter(r=>r.world==='surprise').map(({m,recovered,median,mean,lo,hi})=>({m,recovered,median,mean,lo,hi})))
