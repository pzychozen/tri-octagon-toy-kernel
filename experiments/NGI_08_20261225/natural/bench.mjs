// External evaluator. The two communication modules never receive a training
// layout, expected width, label or previous sample from this file.
import assert from 'node:assert/strict'
import {writeFileSync} from 'node:fs'
import {live,shutter,contact,select,fixedScale,model} from './local.mjs'
import {asyncLive,reader} from './duplex.mjs'
import {make,advance,observe,input,startRows,rngFor} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {gate} from '../../../notebook/TriOcta_Lab/web/inner-gate.js'
import {portalPhysics as P} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
import {write,standard} from '../../../notebook/TriOcta_Lab/web/portal-gate-math.js'
const {PI,sin,cos,abs,max,min,sign}=Math,H=PI/2
const seed=810519,r=rngFor(seed),rows=startRows(seed+1,1024)
const face=u=>make('fixed',u,2*PI*r())
const coord=p=>p.pair.flatMap(u=>[...u.x,...u.y])
const check={scale:fixedScale,checks:0,minEdge:1,unaltered:[],active:0}
assert(abs(fixedScale-(1+Math.sqrt(3))/3)<1e-14)
for(const n of [150,510,772,4632]){
 let hits=0
 for(let t=0;t<n;t++){
  const q=15+60*(t+.5)/n,g=gate(model,fixedScale,q),active=contact(q)
  hits+=+active
  assert.equal(active,t<n/2)
  for(const p of g.panels){
    check.checks++
    assert.equal(!!p.count,active)
    assert.equal(p.roots,p.count*2)
    for(const a of p.arcs)if(a.active)for(const hit of a.cuts){
      check.active++;check.minEdge=min(check.minEdge,hit.margin)
    }
  }
 }
 check.unaltered.push({ticks:n,hits})
}
const results={seed,check,channel:{},aligned:{sourceMatches:0,forceOnlyMatches:0,worstGainDrift:0},examples:[]}
const record=(name,q,w,expect)=>{
 const st=results.channel[name]??={n:0,correct:0,erased:0,wrong:0,wrongSign:0,badWidth:0,
    maxErrDeg:0,peakBoundDeg:0,maxLatency:0,first:null}
 st.n++;st.maxLatency=max(st.maxLatency,q.samples??q.ticks)
 const delta=q.k===null?null:abs(q.k-abs(w)/2)
 if(q.k===null)st.erased++
 else {
   st.maxErrDeg=max(st.maxErrDeg,delta*180/PI)
   st.peakBoundDeg=max(st.peakBoundDeg,q.error*180/PI)
   const bad=delta>q.error+1e-10,wrongSign=q.sign!==sign(w)
   st.wrongSign+=+wrongSign;st.badWidth+=+bad
   if(wrongSign||bad)st.wrong++;else st.correct++
 }
 if((q.k===null||delta>q.error+1e-10||q.sign!==sign(w))&&!st.first)st.first={w,...q}
 if(expect==='ok')assert(q.k!==null&&delta<=q.error+1e-10&&q.sign===sign(w),name)
 if(expect==='empty')assert(q.k===null)
}
const signs=[-1,1]
for(let i=0;i<512;i++){
 const a=face(rows[2*i]),b=face(rows[2*i+1]),j=i>>1
 advance(a,4096);advance(b,4096)
 const w=signs[i%2]*j*PI/255
 const before=observe(b,input[0])
 const turn=observe(a,input[0])
 P.transform(a.pair[0],'turn',w-Math.atan2(turn.i,turn.r))
 const shift=2*PI*r()
 for(const u of a.pair)P.transform(u,'turn',shift)
 const base={pair:b.pair.map(P.copy)}
 const plan={stop:510,steps:Array.from({length:510},(_,t)=>({i:t,enabled:shutter(a.pair,15+30*(t+.5)/255)}))}
 const test=write([a.pair[0],b.pair[0]],{...standard(),a:'Z',b:'Z',route:'spring'},plan,0)
 const f=live(a,b)
 assert.deepEqual(test.b,b.pair[0]);results.aligned.sourceMatches++
 assert.equal(f.count,j)
 if(j&&j<255)record('aligned',f,w,'ok')
 else {
   assert.equal(f.sign,0)
   assert.equal(f.k,j===0?null:H)
   results.examples.push({w,...f})
 }
 if(j>0&&j<255)record('blocked',live(a,b,{route:'blocked'}),w,'empty')
 const ref=j>0&&j<255?1020:510
 advance(base,ref);assert.deepEqual(coord(base),coord(b))
 results.aligned.forceOnlyMatches++
 results.aligned.worstGainDrift=max(results.aligned.worstGainDrift,abs(before.gain-observe(b,input[0]).gain))
 if(j===0||j===255) continue
 const origin=60*r(),ratio=.95+.1*r(),baseConf={ratio,origin}
 record('dualGrid',asyncLive(a,b,{...baseConf}),w)
 record('dualGridLong',asyncLive(a,b,{...baseConf,ticks:510,period:320}),w)
 record('dualGridBlocked',asyncLive(a,b,{...baseConf,route:'blocked'}),w,'empty')
 // Continuous test widths within the two benchmark banks' known range.
 const next=sign(w)*(15+150*r())*PI/180
 const old=observe(a,input[0])
 P.transform(a.pair[0],'turn',next-Math.atan2(old.i,old.r))
 record('continuous150',live(a,b,{levels:75}),next,'ok')
 record('continuous510',live(a,b),next,'ok')
 for(const mismatch of [.95,1,1.05,ratio]){
   const name=mismatch===ratio?'random':String(mismatch)
   record('dual'+name,asyncLive(a,b,{origin,ratio:mismatch}),next,'ok')
 }
 record('dualLong',asyncLive(a,b,{...baseConf,ticks:510,period:320}),next,'ok')
 record('backwards',asyncLive(a,b,{origin,ratio:-ratio}),next)
 for(const [name,amplitude,threshold] of [
   ['rawNoise',1e-8,1e-10],['thresholdNoise',1e-8,1e-6],
   ['thresholdBigger',1e-4,2e-4],['thresholdLarge',5e-4,1e-3]]){
   record(name,asyncLive(a,b,{...baseConf,threshold,noise:()=>amplitude*(2*r()-1)}),next)
 }
}
assert.equal(results.channel.backwards.wrongSign,508)
console.table(Object.entries(results.channel).map(([name,{n,correct,erased,wrong,wrongSign,badWidth,maxErrDeg,maxLatency}])=>
 ({name,n,correct,erased,wrong,wrongSign,badWidth,maxErrDeg,maxLatency})))
console.log(check,results.aligned)
writeFileSync('bench.json',JSON.stringify(results,null,2)+'\n')
