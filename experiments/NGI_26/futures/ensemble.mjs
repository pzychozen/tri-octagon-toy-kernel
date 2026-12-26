// Conditional continuations. Only the evaluator ever runs paired worlds.
import {scene,pair,episode,knock,full,N,coin} from '../../NGI_25_Doubt/pilot/decide.mjs'
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {gzipSync,gunzipSync} from 'node:zlib'
export function save(name,rows){
 const file=new URL(name,import.meta.url),gz=name.endsWith('.gz')
 const s=[Object.keys(rows[0]),...rows.map(Object.values)].map(a=>a.join(',')).join('\n')+'\n'
 if(process.argv.includes('--write'))writeFileSync(file,gz?gzipSync(s):s)
 else assert((gz?gunzipSync(readFileSync(file)).toString():readFileSync(file,'utf8')).replaceAll('\r','')===s,'Mismatch '+name)
}
const policy={...knock(48),stop:'interval',mask:56}
const delay=z=>z<.08?1:z<.92?2:3
function continuation(e,U,cut){
 const {seed,D,b,calendar}=e
 let block=cut
 while(block>0&&e.flags[block-1]===e.flags[cut])block--
 const shortest=Math.max(300,cut+1-block)
 const free=calendar==='free'
 let last=0
 if(free){
   const ext=(t,r)=>coin(seed+10000,0,0,t,r)
   for(let m=+(ext(0,77)<.5);m<=cut;m+=delay(ext(m,76))){
      last=m
      assert.equal(e.Uexit[m],ext(m,75)>=.25?U.pin[m]:-1)
   }
   assert(cut-last<=2)
 }
 return stream=>{
   // Independent pseudorandom draws keyed by branch pair, tick and role.
   const rnd=(t,k)=>coin(stream,0,0,t,560+k)
   // Conditional duration given all flags through cut. Allow a flip at cut+1.
   const flags=e.flags.slice()
   let v=flags[cut],r=block+shortest+Math.floor((701-shortest)*rnd(block,0))
   assert(r>cut)
   while(r<N){
     v^=1
     const stop=r+300+Math.floor(401*rnd(r,1))
     flags.fill(v,r,Math.min(stop,N));r=stop
   }
   const Uexit=e.Uexit.slice();Uexit.fill(-1,cut+1)
   // Condition on the last attempted opportunity, even if skipped or inactive.
   let m=cut+1
   if(free){
     const a=cut-last,draw=rnd(last,2)
     m=last+(a===0?delay(draw):a===1?(draw<84/92?2:3):3)
   }else if((m&1)!==((b+D)&1))m++
   assert(m>cut)
   for(;m<N;m+=free?delay(rnd(m,3)):2)if(rnd(m,4)>=.25)Uexit[m]=U.pin[m]
   return {...e,flags,Uexit}
 }
}
const signed=x=>+(x>0)
function fork(e,mode){
 const donor=episode(e,2,full)
 const x=episode(e,mode,policy,donor)
 const y=episode(e,mode,{...policy,extra:1},donor)
 if(x.log.knocks===y.log.knocks)return null
 const t=y.acts.findIndex((a,i)=>x.acts[i]!==a)
 assert(t>=0&&x.acts[t]===0&&y.acts[t]===1)
 assert.equal(y.log.knocks,x.log.knocks+1)
 return {x,y,t,gain:y.log.effects-x.log.effects,net:y.log.net100-x.log.net100}
}
const prefixes=[],draws=[]
let stream=0
function study(e,U,mode,ref,id,n,wait){
 const cut=ref.t+wait,draw=continuation(e,U,cut)
 assert(cut<N)
 const {seed,D,b,calendar}=e
 const out={id,seed,D,b,calendar,mode,start:ref.t,wait,n,origGain:ref.gain,origNet100:ref.net}
 const gains=[],nets=[]
 for(let trial=0;trial<n;trial++){
   const future=draw(++stream),z=fork(future,mode)
   assert(z&&z.t===ref.t)
   for(const key of ['x','y']){
     const candidate=z[key],base=ref[key]
     for(const field of ['heard','acts'])
       assert.deepEqual(candidate[field].subarray(0,cut+1),base[field].subarray(0,cut+1))
     for(const field of ['tape','qpost'])
       assert.deepEqual(candidate[field].subarray(0,cut+1),base[field].subarray(0,cut+1))
   }
   draws.push({id,wait,trial,stream,hold:z.x.log.effects,send:z.y.log.effects,gain:z.gain,net100:z.net})
   gains.push(z.gain);nets.push(z.net)
 }
 const stats=(list,key,actual)=>{
    const mean=list.reduce((a,b)=>a+b,0)/n
    const sd=Math.sqrt(list.reduce((v,x)=>v+(x-mean)**2,0)/(n-1))
    const pos=list.filter(x=>x>0).length,neg=list.filter(x=>x<0).length
    list.sort((a,b)=>a-b)
    const quantile=p=>list[Math.ceil(n*p)-1]
    const values={mean,sd,se:sd/Math.sqrt(n),low:list[0],p05:quantile(.05),median:quantile(.5),p95:quantile(.95),high:list[n-1],
        pos,neg,zero:n-pos-neg,strictReverse:actual===0?'':(actual>0?neg:pos)/n,
        actionSwitch:(signed(actual)?n-pos:pos)/n,oppositeDraws:2*pos*neg/(n*(n-1))}
    for(const [k,v] of Object.entries(values))out[key+'_'+k]=v
 }
 stats(gains,'effects',ref.gain);stats(nets,'net100',ref.net)
 prefixes.push(out)
}
function run(){
 const dir=process.argv[2]
 for(const [s,D,b,mode,start,effect] of [[115100,20,1,0,783,70],[175132,19,0,1,366,-49]]){
   const T=pair(s,dir),e=scene(T,s,D,b,'free'),ref=fork(e,mode)
   assert.deepEqual([ref.t,ref.gain],[start,effect])
   for(const wait of [0,480])study(e,T[1],mode,ref,s,2048,wait)
   console.log('Diagnostics',s)
 }
 let id=0
 for(let s=275100;s<275228;s++){
   const T=pair(s,dir)
   for(const D of [18,19,20])for(const b of [0,1])for(const calendar of ['paired','free']){
     const e=scene(T,s,D,b,calendar)
     for(const mode of [0,1]){
       const ref=fork(e,mode)
       // Strict reply-only worlds cannot eliminate the actual delay.
       assert.equal(fork({...e,replyOnly:true},mode),null)
       if(!ref)continue
       id++
       study(e,T[1],mode,ref,id,64,0)
       if(ref.t+480<N)study(e,T[1],mode,ref,id,64,480)
     }
   }
   if((s-275099)%32===0)console.log('Pairs',s-275099,'eligible prefixes',id)
 }
 save('prefixes.csv',prefixes);save('draws.csv.gz',draws)
 const rows=[]
 for(const wait of [0,480])for(const calendar of ['all','free','paired']){
   const zs=prefixes.filter(r=>r.id<100000&&r.wait===wait&&(calendar==='all'||r.calendar===calendar))
   const sum=k=>zs.reduce((x,r)=>x+r[k],0),num=f=>zs.filter(f).length
   rows.push({wait,calendar,prefixes:zs.length,pairs:new Set(zs.map(r=>r.seed)).size,n:sum('n'),
     original:sum('origGain'),originalPoints:sum('origNet100')/100,expected:sum('effects_mean'),expectedPoints:sum('net100_mean')/100,
     mcSEpoints:Math.sqrt(zs.reduce((x,r)=>x+r.net100_se**2,0))/100,
     better:sum('effects_pos'),worse:sum('effects_neg'),same:sum('effects_zero'),
     betterNet:sum('net100_pos'),bothSigns:num(r=>r.effects_pos&&r.effects_neg),
     bothActions:num(r=>r.net100_pos&&r.net100_neg),positiveMeans:num(r=>r.net100_mean>0),
     contraryAction:sum('net100_actionSwitch')/zs.length,strictOpposite:sum('effects_oppositeDraws')/zs.length})
 }
 save('overview.csv',rows)
 console.log('Conditional futures',draws.length)
}
if(import.meta.main)run()
