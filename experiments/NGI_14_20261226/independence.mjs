import assert from 'node:assert/strict'
import {P,free,bank,prep,copy,write,read,gaps,drift,third,rotate,hold,mod,turnTo,setBranch,codes,emit,csv,sectors,branch,outer} from './cells.mjs'
const metric=(a,b,keys)=>Math.max(...a.map((s,i)=>Math.max(...keys.map(k=>Math.abs(s[k]-b[i][k])))))
const drive=x=>Math.cos(3*(x*Math.PI/6-.244))
const tag=x=>x?.join('')??'reject'
const steps=4096,n=24
let combinations=0,maxDrive=0
for(let c=0;c<12;c++)for(let d=0;d<12;d++)for(let e=0;e<12;e++){
 const f=prep(395022+c)
 ;[f[2].counter,f[3].counter,f[6].counter]=[c,d,e]
 for(const [a,b] of codes){
  const q=copy(f);write(q,'counters',[a,b])
  for(let t=0;t<12;t++){
   assert.equal(branch(q,6),a);assert.equal(branch(q,2),b)
   for(const j of outer){
    const x=mod(f[j].counter+t,12),y=q[j].counter
    assert.equal(x%4,y%4)
    maxDrive=Math.max(maxDrive,Math.abs(drive(x)-drive(y)))
    q[j].counter=(y+1)%12
   }
   combinations++
  }
 }
}
assert(maxDrive<2e-14)
const results=[],faults=[],examples=[]
const shifts={
 clean:f=>{},global120:f=>rotate(f,third,[0,1,2,3,4,5,6]),phase120:f=>rotate(f,third),phase5:f=>rotate(f,Math.PI/36),
 shift2:f=>f[2].counter=mod(f[2].counter+4,12),shift6:f=>f[6].counter=mod(f[6].counter+4,12),
 shift3:f=>f[3].counter=mod(f[3].counter+4,12),
 late2:f=>free(f[2],'Z'),late3:f=>free(f[3],'Z'),late6:f=>free(f[6],'Z'),
 allTick:f=>hold(f,1),phaseAnd2:f=>{rotate(f,third);f[2].counter=mod(f[2].counter+4,12)},
 reset:f=>outer.forEach(i=>f[i].counter%=4),
 boundary:f=>rotate(f,third/2-P.angle(f[3])),
 noSum:f=>{f[3].x.fill(0);f[3].y.fill(0)},
 inspectorOnly:f=>rotate(f,third,[6])}
for(const mode of bank){
 const tally=Object.fromEntries(Object.keys(shifts).map(name=>[name,{mode,name,right:0,refused:0,wrong:0,oldGapChanged:0}]))
 for(let u=0;u<n;u++){
  const initial=prep(12961470+u),g=gaps(initial)
  // One common free baseline for all 81 ordered replacements.
  const base=copy(initial);hold(base,steps+17)
  for(const old of codes){
   const source=copy(initial);write(source,mode,old);hold(source,17)
   assert.deepEqual(read(source,mode),old)
   for(const next of codes){
    const first=copy(source),other=copy(source),[a,b]=next
    write(first,mode,next)
    // Independent interventions, in both orders. Checked mode needs parity maintenance.
    if(mode==='phases')turnTo(other,b,1);else setBranch(other,2,b)
    if(mode!=='checked')assert.deepEqual(read(other,mode),[old[0],b])
    if(mode==='mixed'||mode==='phases')turnTo(other,a)
    else setBranch(other,6,a)
    if(mode==='checked')turnTo(other,mod(a+b))
    assert.deepEqual(first,other)
    const isolated=copy(source)
    if(mode==='mixed'||mode==='phases')turnTo(isolated,a);else setBranch(isolated,6,a)
    assert.equal(mode==='phases'?sectors(isolated,1):branch(isolated,2),old[1])
    const delta=[2,3,6].map(i=>mod(first[i].counter-source[i].counter,12))
    const rotation=mod(sectors(first)-sectors(source))*120
    assert.deepEqual(read(first,mode),next)
    hold(first,steps)
    const f=JSON.parse(JSON.stringify(first))
    assert.deepEqual(read(f,mode),next)
    const err=drift(g,f),state=metric(f,base,['z','h','v','m'])
    const j=Math.max(...outer.map(i=>Math.abs(P.J(f[i])-P.J(base[i]))))
    assert(err<1e-10&&state<1e-10)
    if(mode==='counters')assert(j===0)
    results.push({mode,u,fromA:old[0],fromB:old[1],a,b,rotation,innerTurn:mod(sectors(first,1)-sectors(source,1))*120,dc2:delta[0],dc3:delta[1],dc6:delta[2],readA:read(f,mode)[0],readB:read(f,mode)[1],err,state,j})
    if(old[0]===0&&old[1]===0){
     if(u===0)examples.push({mode,a,b,phase:f.map(P.angle),c:f.map(s=>s.counter),err,j})
     for(const [name,fn] of Object.entries(shifts)){
      const q=copy(f);fn(q)
      const got=read(q,mode),r=tally[name]
      r[!got?'refused':tag(got)===tag(next)?'right':'wrong']++
      if(name==='noSum'||drift(g,q)>1e-8)r.oldGapChanged++
     }
    }
   }
  }
 }
 faults.push(...Object.values(tally))
}
// A connected relative chart cannot see an absolute turn. Test modes that use J as well.
const modes=[]
for(const kind of ['Z','I','H'])for(const mode of bank){
 let diff=0,maxH=0,maxM=0,changedJ=0
 for(let u=0;u<n;u++)for(const word of codes){
  const a=prep(102309+u),b=copy(a);write(b,mode,word)
  if(Math.abs(P.J(a[3])-P.J(b[3]))>1e-10)changedJ++
  let peak=0
  for(let j=0;j<256;j++)for(const i of a.keys()){
    for(const z of [a[i],b[i]])free(z,kind)
    peak=Math.max(peak,Math.abs(a[i].h-b[i].h))
    maxM=Math.max(maxM,Math.abs(a[i].m-b[i].m))
  }
  diff+=+(peak>1e-10);maxH=Math.max(maxH,peak)
 }
 modes.push({kind,mode,diff,maxH,maxM,changedJ})
}
const summary=bank.map(mode=>{
 const rows=results.filter(r=>r.mode===mode)
 const max=k=>Math.max(...rows.map(x=>x[k]))
 return {mode,holds:rows.length,unique:new Set(rows.map(r=>[r.fromA,r.fromB,r.a,r.b].join(''))).size,
   maxGap:max('err'),maxShell:max('state'),rawJchanged:rows.filter(r=>r.j>1e-10).length}
})
const report={combinations,maxDrive,n,steps,summary,modes}
csv('transitions',results);csv('damage',faults);csv('observers',modes)
emit('nine.json',JSON.stringify({...report,examples},null,2)+'\n')
console.log(report)
