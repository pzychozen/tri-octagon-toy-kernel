// Post-settle continuous faces and an asynchronous receiver with no shared
// angular origin. Only the local velocity residual enters its edge counter.
import {make,advance,observe,input,startRows,rngFor} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {portalPhysics as P} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
import {free,write,standard} from '../../../notebook/TriOcta_Lab/web/portal-gate-math.js'
import {encode,frameTicks,decode,isOpen} from './pulse.mjs'
import {listen} from './duration.mjs'
import {localK,link,springSignal,live} from './spring.mjs'
import {writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const slip=process.argv.includes('--slip')
const seed=963203,rng=rngFor(seed),rows=startRows(seed+1,1024)
const state=u=>make('fixed',u,2*Math.PI*rng())
const prep=t=>{advance(t,4096);return t}
const bits=8,spacing=5,N=frameTicks(bits,spacing),limit=Math.ceil(2.2*N)+3
const report={seed,bits,spacing,N,limit,live:0,asynchronous:0,n:0,truth:0,first:null,preGain:0,postGain:0,postFree:0,
  maxError:0,maxWait:0,maxCoordinate:0,minimumResidual:1,maxShut:0,hShift:0,equivalent:0}
const gap=(x,y)=>Math.max(...x.map((t,j)=>Math.abs(t-y[j])))
const coordinates=u=>u.pair.flatMap(t=>t.x.concat(t.y))
const gains=u=>input.map(v=>observe(u,v).gain)
for(let i=0;i<512;i++){
  const a=prep(state(rows[2*i])),b=prep(state(rows[2*i+1]))
  const j=i%256,k=Math.PI/2*j/255
  const {r,i:im}=observe(a,input[0])
  P.transform(a.pair[0],'turn',2*k-Math.atan2(im,r))
  const [da,db]=[6*rng(),6*rng()]
  P.transform(a.pair[0],'turn',da);P.transform(a.pair[1],'turn',slip?db:da)
  const baseline=gains(b)
  // Matched free-evolution and source-check controls are evaluator-only.
  const ref={pair:b.pair.map(P.copy)}
  const heard=Math.round(localK(a.pair)*255/(Math.PI/2))
  const ticks=frameTicks(bits),pulseScale=encode(localK(a.pair),bits)
  const plan={stop:ticks,steps:Array.from({length:ticks},(_,n)=>({i:n,enabled:isOpen(pulseScale,60*(n+.23)/ticks)}))}
  const audit=write([a.pair[0],b.pair[0]],{...standard(),a:'Z',b:'Z',route:'spring'},plan,0)
  const first=live(a,b,bits)
  assert.deepEqual(audit.b,b.pair[0])
  report.equivalent++
  report.live+=+(first.count===j+1)
  assert.equal(first.count,heard+1)
  report.preGain=Math.max(report.preGain,gap(baseline,gains(b)))
  const scale=encode(localK(a.pair),bits,spacing),recv=listen(bits,spacing)
  const phi=360*rng(),tau=N*(.90+.2*rng()),dir=i%2?-1:1
  let dec=null
  for(let n=0;n<limit;n++){
    const u=b.pair[0],{h,v}=u
    const enabled=isOpen(scale,phi+dir*60*n/tau)
    link(a.pair[0],u,enabled,'spring')
    free(a.pair[1],'Z');free(b.pair[1],'Z')
    const x=Math.abs(springSignal(h,v,u.v,u.z))
    if(enabled)report.minimumResidual=Math.min(x,report.minimumResidual)
    else report.maxShut=Math.max(report.maxShut,x)
    report.truth+=+((x>1e-10)!==enabled)
    if(!dec)dec=recv(x>1e-10)
  }
  advance(ref,ticks+limit)
  report.maxCoordinate=Math.max(report.maxCoordinate,gap(coordinates(ref),coordinates(b)))
  report.hShift=Math.max(report.hShift,Math.abs(b.pair[0].h-ref.pair[0].h))
  report.postGain=Math.max(report.postGain,gap(baseline,gains(b)))
  report.n++
  if(dec&&dec.k===decode(j+1,bits))report.asynchronous++
  else report.first??={j,phi,tau,dir,dec}
  assert(dec&&dec.k===decode(heard+1,bits))
  if(dec){
    report.maxError=Math.max(report.maxError,Math.abs(dec.normalized-(heard+1)*spacing))
    report.maxWait=Math.max(report.maxWait,dec.samples)
  }
  advance(a,4096);advance(b,4096)
  report.postFree=Math.max(report.postFree,gap(baseline,gains(b)))
}
console.log(report)
writeFileSync(slip?'slip.json':'real.json',JSON.stringify(report,null,2)+'\n')
assert(slip||report.live===report.n&&report.asynchronous===report.n)
assert(report.maxCoordinate===0&&report.truth===0)
