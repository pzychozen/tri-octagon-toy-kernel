// NGI 24. Offline actor training and closed-loop replays, standard 047 Exchange.
import {read,readZ,simulate,defaults,az,dist} from '../../NGI_18_Encounter/observer.mjs'
import {measure} from '../../NGI_23_Clocks/independent/drift.mjs'
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
const folder=process.argv[2], N=5000,B=120,price=1 // integer quarter-units per movement
const mod=n=>(n+3)%3, sign=n=>mod(n)===1?1:-1
const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const zeros=()=>new Int8Array(N)
const csv=(file,data)=>writeFileSync(file+'.csv',[Object.keys(data[0]),...data.map(Object.values)].map(r=>r.join(',')).join('\n')+'\n')
const total=(list,k)=>list.reduce((s,x)=>s+x[k],0)
const sources=[0,1]
const dir=[0,1,2].map(j=>[Math.cos(az(j)*Math.PI/180),Math.sin(az(j)*Math.PI/180)])
const det=(i,j)=>Math.sign(dir[i][0]*dir[j][1]-dir[i][1]*dir[j][0])
for(let k=0;k<3;k++)for(let d=0;d<3;d++)for(const pre of [-1,1])for(let j=0;j<3;j++){
 const p=k===j?-pre:pre
 if(mod(j-p)!==d)continue
 if(k===d)assert.equal(p,pre)
 else assert.equal(det(k,d),pre)
}
const hist=()=>({on:0,off:0,heard:0,proof:0})
// Local features only. A controller can sense local Z even with its gate closed.
function key(h){
 const eligible=h.on===h.off?0:h.on>h.off?1:2
 return 3*eligible+(h.proof?2:h.heard?1:0)
}
function tape(seed,side,folder=process.argv[2]){
 const {series,omega}=read(folder,seed)
 const mask=simulate(series,{origin:30},12).frames.map(f=>f.g.mask)
 assert.deepEqual(mask,[1,2,1,2,1,2,1,2,1,2,1,2])
 const pin=zeros().fill(-1),reach=zeros(),angle=new Float64Array(N)
 for(let t=0;t<N;t++){
   const z=readZ(series,t,defaults)
   if(!z.valid||z.side!==2*side-1)continue
   pin[t]=z.j;angle[t]=z.angle
   for(let j=0;j<3;j++)if(dist(z.angle,az(j))<=82+1e-9)reach[t]|=1<<j
   assert(reach[t]&(1<<pin[t]))
 }
 return {pin,reach,angle,omega}
}
const pair=(base,folder=process.argv[2])=>[tape(base,0,folder),tape(base+10000,1,folder)]
// The certificate reader takes age-2D scheduled destinations, heard pins and time.
// A nonzero sign is a claim about the REMOTE pole before its launch.
function inspect(st,t,k,d){
 let target=-1,bit=-1
 if(st.time<t-2)st.sign=0
 if(k>=0){
   if(d<0)st.sign=0 // possible unobserved remote flip
   else if(d!==k){
     const q=det(k,d)
     if(st.sign&&st.sign!==q)target=st.time
     // Deliberate comparator with a single retained sign and no gap check.
     if(st.last&&st.last!==q)bit=st.lastTime
     st.sign=st.last=q;st.time=st.lastTime=t
   }
 }
 return [target,bit]
}
function state(){return {sign:0,time:-1,last:0,lastTime:-1}}
const keys=["contacts","proof","bit","turn"]
const makeFit=()=>arr(2,()=>arr(9,()=>arr(3,()=>({n:0,moves:0,contacts:0,proof:0,bit:0,turn:0}))))
let fit=makeFit()
let random=241224
function randomAction(){
 random=(Math.imul(1664525,random)+1013904223)>>>0
 return Math.floor(3*random/4294967296)
}
// The simulator supplies local contact and launch geometry. Only the grader
// sees remote flips. Decisions are frozen on test. Counterfactual policies
// replay the same local native streams with their own queues and poles.
function run(T,D,start,policy,world,seed,diagnose=false){
 const offset=[0,start],pole=[1,1],sent=[zeros().fill(-1),zeros().fill(-1)]
 const mask=zeros()
 const received=[zeros().fill(-1),zeros().fill(-1)]
 const hits=[zeros(),zeros()],flips=[zeros(),zeros()]
 const reader=arr(2,state),badDelay=arr(2,state),slip=arr(2,state)
 const current=[hist(),hist()]
 const stats={world,seed,D,start,policy,lower:0,upper:0,lowLegs:0,lowFlips:0,legs:0,effects:0,moves:0,
   issued:0,falseProof:0,bit:0,bitFalse:0,inspected:0,cone:0,coneBad:0,shift:0,shiftBad:0,
   safe:0,safeBad:0,badTime:0,timeFalse:0,badPin:0,pinFalse:0}
 const both24=policy==='both24',search=policy==='search',study=policy==='train'
 const act=!both24&&!search&&policy!=='fixed'
 let mover=-1,action=0,cell=null
 function movement(i){
   offset[i]^=1;stats.moves++
   if(cell)cell.moves++
 }
 function grade(s,at,tag,wrong){
   if(at<0)return
   stats[tag]++
   if(!flips[1-s][at-D])stats[wrong]++
 }
 for(let t=0;t<N;t++){
   const w=t%B
   if(act&&w===0){
     mover=(t/B)%2
     const context=key(current[mover])
     action=study?randomAction():policy==='quiet'?+!current[mover].heard:
       policy==='seek'?+!current[mover].proof:tables[policy][mover][context]
     cell=study&&t+B<=N?fit[mover][context][action]:null
     if(cell)cell.n++
     for(const i of sources){current[i]=hist()}
     if(action===1)movement(mover)
   }
   if(act&&action===2&&w>0&&w%24===0)movement(mover)
   if(both24&&t&&t%24===0){movement(0);movement(1)}
   if(search&&!stats.lower&&t&&t%12===0)movement(0)
   for(const i of sources){
     const j=T[i].pin[t],open=((t+offset[i])&1)===i
     const active=j>=0&&open
     if(j>=0)current[i][open?'on':'off']++
     const a=sent[1-i][t-D]
     const d=active&&a>=0&&(T[i].reach[t]&(1<<a))?a:-1
     const turn=d>=0&&d===j
     if(turn)pole[i]*=-1
     if(active)sent[i][t]=mod(j-pole[i])
     // Contact sensor sees the hit pin. It never reads an incoming destination on silence.
     const k=sent[i][t-2*D]??-1
     const [when,bit]=inspect(reader[i],t,k,d)
     if(world==='prior'&&policy==='search'&&seed===35103&&start===1&&!i&&t===365){
        assert.deepEqual([sent[i][333],sent[i][334],sent[i][335],received[i][363],d,when],[1,-1,2,0,0,363])
     }
     received[i][t]=d
     const contact=d>=0
     if(contact)current[i].heard++
     if(when>=0)current[i].proof++
     // Training by local feedback on a single executed action, after wash-in.
     if(cell&&i===mover&&w>=48){
       cell.contacts+=+contact;cell.turn+=+turn
       cell.proof+=+(when>=0);cell.bit+=+(bit>=0)
     }
     // Independent scoring below. None of these fields enter a fitted rule.
     hits[i][t]=+contact;flips[i][t]=+turn
     if(contact){
        stats[i?'upper':'lower']++
        const both=hits[1-i][t-D],effect=flips[1-i][t-D]
        stats.legs+=both;stats.effects+=effect
        if(!i){stats.lowLegs+=both;stats.lowFlips+=effect}
     }
     grade(i,when,'issued','falseProof');grade(i,bit,'bit','bitFalse')
     if(!diagnose)continue
     const [off]=inspect(badDelay[i],t,sent[i][t-2*(D-1)]??-1,d)
     const [bad]=inspect(slip[i],t,k,d<0?d:mod(d+1))
     grade(i,off,'badTime','timeFalse');grade(i,bad,'badPin','pinFalse')
     if(i||!contact||k<0||k===d)continue
     // A separate comparator sees the received normalized packet.
     const m=measure({bearing:T[i].angle[t],change:turn,packet:T[1-i].omega[t-D]})
     assert.equal(m.d,d);stats.inspected++
     const z=(t-D)%12,allow=m.allow
     const cert=x=>x===3&&k===mod(d-1)||x===12&&k===mod(d+1)
     mask[t]=+cert(allow[z])+2*cert(allow[(z+1)%12])+4*cert(allow[z]|allow[(z+1)%12]|allow[(z+2)%12])
     if(cert(allow[z]))grade(i,t,'cone','coneBad')
     if(cert(allow[(z+1)%12]))grade(i,t,'shift','shiftBad')
     // Reported phase is z+1. Allow either neighbor of that reported phase.
     if(cert(allow[z]|allow[(z+1)%12]|allow[(z+2)%12]))grade(i,t,'safe','safeBad')
   }
 }
 assert.equal(stats.falseProof+stats.coneBad+stats.safeBad,0)
 if(policy==='proof'||policy==='contacts'||policy==='quiet'||policy==='search'){
   const r=sources.map(i=>verify(sent[i],received[i],D,flips[1-i],policy,world,seed,start,diagnose&&!i?mask:null))
   assert.equal(total(r,'known')-total(r,'far'),stats.issued)
   assert.equal(total(r,'unlimited'),stats.bit)
   assert.equal(total(r,'unlimitedWrong'),stats.bitFalse)
   if(import.meta.main)extra.push(...r.map((o,i)=>({...o,side:i})))
 }
 stats.net4=4*stats.effects-price*stats.moves
 stats.both=+(stats.lower>0&&stats.upper>0)
 stats.success=+(stats.effects>0)
 return stats
}
// Independent slow test on a given traffic history. The origin sees only
// its own scheduled targets K and arrivals R. Returns are graded later.
function verify(K,R,D,opposite,which,world,seed,start,mask){
 let union=0,cautious=0,shifted=0,wrongUnion=0
 const z={world,seed,D,start,policy:which,known:0,wrong:0,far:0,latency:0,maxWait:0,
   tried:0,ambiguous:0,unknown:0,unknownWrong:0,pair2:0,unlimited:0,unlimitedWrong:0}
 // Keep the previous pin sign until a possible unnoticed reversal intervenes.
 let q=0,last=-1,long=0,time=-1
 for(let t=0;t<N;t++){
    const k=K[t-2*D]??-1,d=R[t]
    if(k<0||k===d)continue
    if(d<0){q=0;continue}
    // Direct arithmetic instead of determinants, opposite sign convention OK if consistent.
    const x=sign(d-k)
    if(q&&x!==q){
       if(!opposite[last-D])z.wrong++
       if(mask)mask[last]|=8
       z.known++;z.latency+=t-last;z.maxWait=Math.max(z.maxWait,t-last)
       if(t-last>2)z.far++
    }
    if(long&&x!==long){
       z.unlimited++
       if(!opposite[time-D])z.unlimitedWrong++
    }
    q=long=x;time=last=t
 }
 // No exact lag supplied to this reader. Issue a certificate only for
 // the SAME contact if every delay permits the same deduction at +2.
 if(D>=16)for(let t=2;t<N;t++){
    if(R[t]<0||R[t-2]<0)continue
    z.tried++
    const possible=lag=>{
      const a=t-2-2*lag,b=t-2*lag
      if(a<0||K[a]<0||K[b]<0||K[a]===R[t-2]||K[b]===R[t])return false
      if(K[a+1]>=0&&K[a+1]!==R[t-1])return false
      return sign(R[t]-K[b])!==sign(R[t-2]-K[a])
    }
    if(possible(D))z.pair2++
    if([16,17,18,19,20].every(possible)){
       z.unknown++
       if(!opposite[t-2-D])z.unknownWrong++
    }else z.ambiguous++
 }
 if(mask)for(let t=0;t<N;t++){
   const m=mask[t]
   if(m&9){union++;assert(opposite[t-D])}
   if(m&12){cautious++;assert(opposite[t-D])}
   if(m&10){shifted++;if(!opposite[t-D])wrongUnion++}
 }
 Object.assign(z,{union,cautious,shifted,wrongUnion})
 assert.equal(z.wrong+z.unknownWrong,0)
 return z
}
const extra=[]

const tables={},weights=[]
const arg=a=>a.indexOf(Math.max(...a))
function train(folder=process.argv[2]){
 random=241224
 fit=makeFit()
 weights.length=0
 for(let seed=15100;seed<15228;seed++){
 const T=pair(seed,folder)
 for(const start of [0,1])run(T,15,start,'train','learn',seed)
}
// Encode three expected action scores as a vector in the pin plane.
// Exact integer projection and direct arithmetic ranking are compared.
for(const objective of keys)for(const cost of [1,0,4]){
 const name=objective+(cost===1?'':cost===0?'Free':'High')
 tables[name]=fit.map((rows,side)=>rows.map((cells,context)=>{
   const counts=cells.map(c=>c.n),eligible=counts.every(x=>x>=4)
   const s=cells.map((c,j)=>(4*c[objective]-cost*c.moves)*counts[(j+1)%3]*counts[(j+2)%3])
   const [a,b,c]=s,x=2*a-b-c,y=b-c
   const dots=[2*x,-x+3*y,-x-3*y]
   assert(dots.every(Number.isSafeInteger));assert.equal(arg(s),arg(dots))
   const action=eligible?arg(dots):0
   weights.push({name,side,context,counts:counts.join('/'),x,y,action})
   return action
 }))
}
return {tables,weights,fit}
}

export {tape,pair,inspect,state,verify,hist,key,mod,sign,det,run,train,tables,N,B,price,arr,zeros,total}
if(import.meta.main){
assert(folder,'Provide the directory of prepared NGI 24 samples')
train(folder)
const records=[],refs=readFileSync(new URL('../../NGI_23_Clocks/route-seeds.csv',import.meta.url),'utf8').trim().split(/\r?\n/).slice(1)
const ref=new Map(refs.map(s=>{const a=s.split(',');return [[a[3],a[0],a[1],a[2]].join(),a]}))
// Use the selected pin direction itself in every frozen decision.
// Collapse the proof flag and check the two action maps exhaustively.
for(let i=0;i<2;i++){
   assert.deepEqual(tables.proof[i],tables.bit[i])
   for(let k=0;k<9;k++)assert.equal(tables.proof[i][k],+(k===6))
}
const methods=['fixed','search','both24','quiet','seek','turn','bit','contacts','proof','proofFree','proofHigh']
const tests=[['prior',35100,[15]],['new',55100,[15,16,17,18,19,20]]]
for(const [world,base,ds] of tests)for(let seed=base;seed<base+128;seed++){
 const T=pair(seed)
 for(const D of ds)for(const start of [0,1])for(const pol of methods){
   const row=run(T,D,start,pol,world,seed,['proof','fixed','search'].includes(pol))
   if(world==='prior'&&['fixed','search','both24'].includes(pol)){
      const kind={fixed:['fixed',0],search:['lowerRepeat',12],both24:['bothBlind',24]}[pol]
      {
         const r=ref.get([seed,start,...kind].join())
         const results=[row.lower,row.upper,row.lowLegs,row.lowFlips]
         assert.deepEqual(results,[4,5,8,9].map(i=>+r[i]))
         if(pol!=='both24')assert.deepEqual([row.cone,row.shift-row.shiftBad,row.shiftBad],[10,14,15].map(i=>+r[i]))
      }
   }
   records.push(row)
 }
 if(seed===base)console.log(world,'first passed')
}
const sums=[]
for(const world of ['prior','new'])for(const lag of (world==='prior'?[15]:[15,16,17,18,19,20,0]))for(const begin of [0,1,2])for(const method of methods){
 const rs=records.filter(r=>r.world===world&&(lag===0?r.D>15:r.D===lag)&&(begin===2||r.start===begin)&&r.policy===method)
 const z={world,lag,begin,method,n:rs.length}
 for(const k of Object.keys(rs[0]).slice(5))z[k]=total(rs,k)
 z.contacts=z.lower+z.upper;z.score=z.net4/4
 sums.push(z)
}
csv('test',records);csv('summary',sums);csv('weights',weights)
csv('additional',extra)
for(const [name,subset] of [['original',extra.filter(x=>x.world==='prior'&&x.side===0&&x.policy==='search'&&x.start===1)],['held',extra.filter(x=>x.world==='new'&&x.policy==='proof'&&x.D>15)]]){
 console.log(name,'combined',Object.fromEntries(['known','far','wrong','latency','pair2','unknown','unknownWrong','unlimited','unlimitedWrong','union','cautious','shifted','wrongUnion'].map(k=>[k,total(subset,k)])))
}
console.log(records.length,'checked')

}
