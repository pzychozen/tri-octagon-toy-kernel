// The sender controls a scale. Only the 042 force itself reaches a receiver.
// Same force equations, order and integration as portal-gate-math.js write().
// Lives advance in place. No stored clone, teaching vector, or past pulse.
import {readFileSync} from 'node:fs'
import {frame} from '../../../notebook/TriOcta_Lab/web/cube-math.js'
import {panelMap,readPanels} from '../../../notebook/TriOcta_Lab/web/portal-panel.js'
import {preparePair,free} from '../../../notebook/TriOcta_Lab/web/portal-gate-math.js'
import {target,portalPhysics as P} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
import {encode,frameTicks,decode,isOpen} from './pulse.mjs'
const g=JSON.parse(readFileSync(new URL('../../../notebook/043_Monster_Cube/geometry.json',import.meta.url)))
const Pmap=panelMap(frame({vertices:g.shell,faces:g.faces}))
export function localK(pair){
  const [a,b,c]=readPanels(pair,Pmap).powers
  const r=a-(b+c)/2,i=Math.sqrt(3)*(b-c)/2
  if(Math.hypot(r,i)<1e-10)throw Error('Absent local carrier')
  return Math.abs(Math.atan2(i,r))/2
}
// Receiver. No donor or gate state visible here.
export function springSignal(h,v,nextV,nextZ){
  return nextV-.8*v-.05*nextZ+.30*(h-target)
}
export function link(a,b,enabled,route){
  const prox=P.gate(a.h)
  const gain=enabled&&(route==='gate'||route==='gain')?.03*prox*P.gate(b.h)*(P.rho(a)-.5):0
  const force=enabled&&(route==='gate'||route==='spring')?-.1*(b.h-target)*prox:0
  free(a,'Z')
  P.step(b,gain,-.30*(b.h-target)+force,.8,'Z')
}
function convey(k,a,b,ia,ob,bits,{spacing=1,offset=.23,slip=0,route='spring'}={}){
  const ticks=frameTicks(bits,spacing),s=encode(k,bits,spacing)
  let count=0
  for(let n=0;n<ticks;n++){
    const v=b.v,h=b.h
    link(a,b,isOpen(s,60*(n+offset)/ticks),route)
    if(ia)free(ia,'Z')
    if(ob)free(ob,'Z')
    count+=+(Math.abs(springSignal(h,v,b.v,b.z))>1e-10)
  }
  count+=slip
  return {k:decode(count,bits,spacing),count,ticks}
}
export function live(inner,outer,bits=8,options={}){
  const I=inner.pair??inner,O=outer.pair??outer
  return convey(localK(I),I[0],O[0],I[1],O[1],bits,options)
}
export function spring(k,bits=8,options={}){
  const [a,b]=preparePair({a:'Z',b:'Z',ac:-1,bc:-1},[.47,2.3,0,0])
  return convey(k,a,b,null,null,bits,options)
}
