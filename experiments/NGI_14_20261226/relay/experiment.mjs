// Paired, live listeners with no access to teacher metadata during transport.
import assert from 'node:assert/strict'
import {writeFileSync,readFileSync} from 'node:fs'
import {link} from '../../NGI_07_20261225/gate/spring.mjs'
import {P,free,states,read,list,dist,sum,ci} from '../../NGI_13_20261226/common.mjs'
import {tape} from '../../NGI_13_20261226/stream/wire.mjs'
import {mod,pattern,startAngle} from '../../NGI_13_20261226/orientation/receiver.mjs'
import {bank,orders,assignment,capture,infer,angleChange,wait,store,turn,observe,maskFor,third,copyRead,chart,bridge} from './receiver.mjs'
import {listen} from './decoder.mjs'
const {abs,max,min}=Math
const K=1200,delay=3500+384+24*360+960+360+4096
const arms=['trit','chart','counter','agree','bridge','copy','uniform','chart:all','bridge:all','bridge:outer','agree:outer','agree:both','agree:lag','agree:restart']
function csv(file,rows){
 const fields=Object.keys(rows[0])
 const text=[fields.join(','),...rows.map(r=>fields.map(k=>{
   assert(r[k]!==undefined&&!(typeof r[k]==='number'&&!Number.isFinite(r[k]))&&!String(r[k]).includes(','))
   return r[k]
 }).join(','))].join('\n')+'\n'
 const path=new URL(file+'.csv',import.meta.url)
 if(process.env.NGI14_VERIFY)assert.equal(readFileSync(path,'utf8').replaceAll('\r','')===text,true,file)
 else writeFileSync(path,text)
}
function deliver(f,input,kind,explicit,old){
 const b=f[2],a=P.copy(states[0][input.ac])
 const H=new Float64Array(13),V=new Float64Array(13),Z=new Float64Array(13)
 let tick=0,right=0,gates=0,first=0,drops=0,abstain=0,diff=0,reads=0
 let mask,initial=-2,changed=0
 const history=[0,0],answers=new Int8Array(K)
 for(let j=0;j<K;j++){
   // The only policy inputs after the disconnected wait are current receiver
   // readings and the optional explicit-control trit. Commit one turn at a time.
   if(j%30===0){
     const k=observe(f,kind,explicit)
     if(!j)initial=k
     changed+=+(k!==initial)
     if(kind!=='uniform'&&kind!=='copy'&&k===-1)abstain++
     mask=maskFor(f,kind,k)
     reads++
     diff=max(diff,angleChange(f,old))
   }
   const packet=input.packets[j]
   P.transform(a,'scale',packet.sign*.01)
   let actual=0
   for(let n=0;n<=12;n++){
     H[n]=b.h+1e-9*input.X[tick];V[n]=b.v+1e-9*input.Y[tick];Z[n]=b.z
     if(n===12)break
     const enabled=mask[(tick+input.origin)%360]===packet.route
     gates+=+enabled;actual|=enabled<<n
     link(a,b,enabled,'spring')
     for(let m=0;m<f.length;m++)if(m!==2)free(f[m],'Z')
     tick++
   }
   const {answer,bits}=listen(H,V,Z,packet.guess,history)
   answers[j]=answer
   drops+=+(bits!==actual)
   const ok=+(answer===packet.sign)
   right+=ok;if(j<600)first+=ok
 }
 assert(f.every(s=>s.m===0)&&a.m===0)
 return {answers,result:{right,first,late:right-first,gates,reads,abstain,initial,changed,drops,
  angleError:max(diff,angleChange(f,old)),parity:+(input.ac%2===+(history[1]<history[0]))}}
}
const prior=read('relay.csv').trim().split('\n').slice(1).map(x=>x.split(',')).filter(a=>a[3]==='stable')
const oldlog=read('relay_log.csv').trim().split('\n').slice(1).map(x=>x.split(','))
const rows=[],raw=[],faults=new Map()
function challenge(name,result){
 const key=name+'/'+result.reason
 faults.set(key,(faults.get(key)||0)+1)
}
for(const row of bank){
 const [h,fav,dir,p0,p1,p2]=row,goal=mod(fav-dir,3)
 let packet,reading
 for(let j=0;j<12;j++){
   const picked=assignment[h]===j
   const rec=capture(row,j,picked),{header,bits}=rec,r=infer(header,bits)
   assert.equal(r.reason,'ok');assert.equal(r.k,goal)
   assert.equal(r.o.start,orders[j].start);assert.equal(r.o.direction,orders[j].direction)
   raw.push({h,j,picked:+picked,sense:r.o.direction,start:r.o.start,header:header.join(' '),
     ticks:r.ticks.join(' '),margin:r.margin,avoid:r.k,split:+(bits[0]&&bits.at(-1)),residual:r.residual})
   if(picked){packet=rec;reading=r}
   // Independently test lost frame boundaries, bad uncertainty and weak signals.
   challenge('short frame',infer(header,bits.slice(0,-1)))
   challenge('missing header pulse',infer(header.slice(1),bits))
   const padded=infer(header,bits.map((b,i)=>i<330&&b))
   challenge(bits.slice(-30).some(Boolean)?'lost final pulses':'blank final zeros',padded)
   if(padded.reason==='ok')assert.equal(padded.k,goal)
   challenge('uncertainty 8',infer(header,bits,8))
   for(const [what,w] of [['uniform',[0,0]],['weak',[.09,0]]]){
     const o=orders[j],p=pattern(w,startAngle(o),o.direction)
     const weak=list(360,n=>p.some(z=>mod((n+.5)/360-z.rise)<z.length))
     const a=infer(header,weak)
     assert.notEqual(a.reason,'ok')
     const starter=[P.copy(states[1][0])],before=JSON.stringify(starter)
     assert.equal(store(starter,a,'agree'),null);assert.equal(JSON.stringify(starter),before)
     challenge(what,a)
   }
 }
 const {f,old,header}=packet
 assert.equal(oldlog[h][3],header.join(' '));assert.equal(oldlog[h][4],reading.ticks.join(' '))
 const input=tape({h:773+h,p0,p1,p2},K)
 let control,uniform
 for(const arm of arms){
   const [kind,fault]=arm.split(':'),cells=f.map(P.copy)
   const beforeChart=chart(cells),beforeBridge=bridge(cells),c2=f[2].counter,c3=f[3].counter
   const write=store(cells,reading,kind)
   assert(write)
   const j3=abs(P.J(cells[3])-P.J(f[3]))
   if(fault==='lag'){
     wait(cells,4095);wait(cells.filter((_,i)=>i!==2),1)
   }else wait(cells,4096)
   if(fault==='all')turn(cells,third,[0,1,2,3,4,5,6])
   if(fault==='outer'||fault==='both')turn(cells,third)
   if(fault==='both')cells[2].counter=(cells[2].counter+4)%12
   if(fault==='restart'){cells[2].counter%=4;cells[3].counter%=4}
   if(kind==='copy')assert(dist(copyRead(cells),reading.w)<1e-9)
   const {result,answers}=deliver(cells,input,kind,write.explicit,old)
   if(kind==='trit')control=answers
   if(kind==='uniform')uniform=answers
   const mismatch=answers.reduce((s,v,i)=>s+(v!==control[i]),0)
   if((!fault&&!['copy','uniform'].includes(kind))||arm==='bridge:all'){
     assert.equal(result.initial,goal);assert.equal(mismatch,0)
   }
   if(fault==='outer'&&kind==='agree')assert.deepEqual(answers,uniform)
   if(fault==='lag')assert.equal(result.abstain,K/30)
   assert(result.angleError<1e-9);assert.equal(result.changed,0)
   if(['trit','uniform','copy'].includes(arm)){
     const ref=prior.find(a=>+a[0]===h&&a[4]===(kind==='trit'?'avoid':kind))
     assert.deepEqual([result.right,result.first,result.late,result.gates,result.drops],ref.slice(5,10).map(Number))
   }
   rows.push({h,arm,goal,beforeChart,beforeBridge,c2,c3,turns:write.spin,addTicks:write.step,
      Jchange:j3,...result,mismatch,wrong:+(result.initial>=0&&result.initial!==goal)})
 }
 if(h%32===31)console.log('Processed',h+1)
}
const armRows=a=>rows.filter(r=>r.arm===a),uniform=armRows('uniform')
const summary=arms.map(arm=>{
 const r=armRows(arm),total=name=>sum(r.map(x=>x[name]))
 const [gain,lo,hi]=ci(r.map((x,i)=>(x.right-uniform[i].right)/K))
 return {arm,n:r.length,correct:total('right'),accuracy:total('right')/(K*r.length),gain,lo,hi,rate:total('right')/((K*12+delay)*r.length),
   mismatch:total('mismatch'),wrong:total('wrong'),abstainedTurns:total('abstain'),contacts:total('gates'),badMasks:total('drops'),
   parityMatches:total('parity'),maxAngleError:max(...r.map(x=>x.angleError)),Jchanges:r.filter(x=>x.Jchange>1e-10).length,
   rotations:r.filter(x=>x.turns!==0).length,counterWrites:r.filter(x=>x.addTicks!==0).length}
})
csv('training',raw);csv('runs',rows);csv('summary',summary)
csv('refusals',[...faults].map(([key,n])=>({trial:key.split('/')[0],reason:key.split('/')[1],n})))
console.log('Registered',raw.length,'smallest gap',min(...raw.map(r=>r.margin)),'wraps',sum(raw.map(r=>r.split)))
console.table(summary.map(({arm,correct,mismatch,wrong,abstainedTurns,Jchanges})=>({arm,correct,mismatch,wrong,abstainedTurns,Jchanges})))
