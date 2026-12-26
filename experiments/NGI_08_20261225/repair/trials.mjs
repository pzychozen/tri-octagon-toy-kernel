import assert from 'node:assert/strict'
import {designs} from '../../NGI_06_20261225/study.mjs'
import {cases} from '../../NGI_07_20261225/blend/angles.mjs'
import {scale,rotate,make,observe,rngFor} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {payload,rel,enroll,plan,tick} from './api.mjs'
const {PI,cos,sin,abs,sign,atan2}=Math
export const D=PI/180,wrap=t=>atan2(sin(t),cos(t))
export function* trials(fresh,live=false){
 const all=designs(fresh),ideal=cases(all,.5),rand=rngFor(98097+fresh)
 for(const [n,d] of all.entries()){
  const z=ideal[n],u=rand()
  const fault=(n%2?1:-1)*(50+29*u)*D
  const o=make('fixed',d.b.row,d.b.bearing)
  const i=make('fixed',d.inside,.271+d.group)
  const {lessons,axes}=d.b
  for(const [h,{k,t}] of lessons.entries()){
   const v=scale(axes[k],t)
   enroll(o,i,v,observe(o,v).response!==sign(t)*d.labels[k],h)
   if(live)tick(o,i,h%2?4097:1)
  }
  const word=payload(i)
  assert(word>=2&&word<510)
  const message={j:word>>1,tag:word%2?-1:1}
  const m=rel(o)
  assert(abs(wrap(m-z.m))<1e-10)
  assert.equal(message.j,Math.round(z.B.h/(PI/2)*255))
  const T=plan(o,message,d.j,9,5*D)
  if(!T)continue
  o.T=T
  yield {n,d,T,m,message,fault,z,i,o}
 }
}
