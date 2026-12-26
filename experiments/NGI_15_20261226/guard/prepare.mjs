// Live NGI 15 enrollment and independent grading boundaries.
import assert from 'node:assert/strict'
import {base,reference,edit,guard} from '../../NGI_14_20261226/guard/guard.mjs'
import {bank,assignment,capture,infer,bridge,turn,third,protectedRead,angleChange,wait} from '../../NGI_14_20261226/relay/receiver.mjs'
import {P,rng} from '../../NGI_13_20261226/common.mjs'
import {make as facePair,startRows} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {D,move,local} from '../../NGI_08_20261225/reader.mjs'
import {encode,decode} from '../../NGI_10_20261225/angle/clock.mjs'
import {encodeInner,encodeOuter,readInner,readOuter} from '../../NGI_10_20261225/trial/register.mjs'
const mod=x=>((x%3)+3)%3
export const faces=s=>[...s.inner,...s.pair,...s.extra]
const rank=([,fav,dir])=>mod(fav-dir)
const match=([h,fav,dir])=>{
 const idx=bank.filter(t=>t[1]===fav&&t[2]===dir).findIndex(t=>t[0]===h)
 return bank.filter(t=>t[1]===fav&&t[2]===-dir)[(idx+13)%32]
}
export const counter=(f,i,j)=>mod(f[i].counter-f[j].counter)
export function put(f,i,j,value){
 const shift=4*mod(value-counter(f,i,j)),c=f[i].counter
 f[i].counter=(c+shift)%12
 assert.equal(f[i].counter%4,c%4)
 assert.equal(counter(f,i,j),value)
 return shift
}
export const read=f=>[counter(f,6,3),counter(f,2,3),bridge(f),counter(f,4,1)-1]
export function replace(f,[a,b,v,m]){
 const prior=bridge(f)
 assert(prior>=0)
 const k=mod(v-prior+1)-1
 if(k)turn(f,k*third)
 return {deg:120*k,dc6:put(f,6,3,a),dc2:put(f,2,3,b),dc4:put(f,4,1,m+1)}
}
// NGI 14 protected fixtures. The two jobs of face 6 are tested separately.
function install(s,h,layout){
 s.extra=startRows(2879914+h,3).map(z=>facePair('fixed',z,0).pair[0])
 const slots=[h%13,Math.floor(h/13)%13]
 const fixture=(k,slot)=>slot?{x:(slot>6?1:-1)*.90,j:(slot-1)%6>=3?4:(slot-1)%6>0?3:2}:{x:k?-.25:.375,n:k?2:0}
 const a=layout==='inspector'?[encode(.375,0),encode(-.25,2),(h%2?32:27)*D]:
       [encodeInner(fixture(0,slots[0])),encodeInner(fixture(1,slots[1])),encodeOuter(slots)]
 s.extra.forEach((f,k)=>move(f,a[k]-local([f,k===2?s.pair[1]:s.inner[1]])))
}
function words(angles,layout){
 const a=angles.slice(2)
 return layout==='inspector'?[decode(a[0]).n,decode(a[1]).n,+(Math.abs(Math.sin(a[2]))>=.5-1e-12)]:
   [...a.slice(0,2).flatMap(x=>{const {n,j}=readInner(x);return [n,j]}),...readOuter(a[2])]
}
export function ready(h,layout='inspector'){
 const {s,goal:g}=base(h)
 reference(s,g)
 install(s,h,layout)
 const old=protectedRead(faces(s))
 assert.equal(edit(s,g.j),g.word)
 audit(s,g,layout,old)
 return {s,g,layout,old}
}
export function audit(s,g,layout,old,undo=false){
 const f=faces(s),v=guard(s,g,undo),gap=angleChange(f,old)
 assert(gap<1e-9)
 assert.deepEqual(words(protectedRead(f),layout),words(old,layout))
 assert(f.every(x=>x.m===0))
 return {...v,gap}
}
export function rollback(s,g,layout,old){
 const prior=read(faces(s))
 assert.equal(edit(s,g.j,true),g.word)
 const post=audit(s,g,layout,old,true)
 assert.deepEqual(read(faces(s)),prior)
 assert(Math.max(...s.T.flat().map((v,i)=>Math.abs(v-+(i===0||i===3))))<1e-9)
 return post
}
export function verifyExit(h,f){
 const {s,g,layout,old}=ready(h)
 const q=f.map(P.copy)
 s.inner=q.slice(0,2);s.pair=q.slice(2,4);s.extra=q.slice(4)
 audit(s,g,layout,old)
 rollback(s,g,layout,old)
 return true
}
function send(f,row,index){
 const burst=capture(row,assignment[row[0]],true,f)
 assert.equal(burst.f,f)
 const r=infer(burst.header,burst.bits)
 assert.equal(r.reason,'ok')
 const shift=put(f,index,3,r.k)
 assert.equal(r.k,rank(row))
 return {k:r.k,header:burst.header.join('-'),counts:r.ticks.join('-'),margin:r.margin,shift}
}
export function prepare(h,layout='inspector'){
 const prep=ready(h,layout),{s,g,old}=prep,f=faces(s)
 const first=bank[h],second=match(first)
 assert(first[0]===h&&first[1]===second[1]&&rank(first)!==rank(second))
 const A=send(f,first,6)
 audit(s,g,layout,old)
 const B=send(f,second,2)
 assert.equal(counter(f,6,3),A.k)
 const request=[A.k,B.k,2,0],mark=replace(f,request)
 assert.equal(mark.dc6+mark.dc2,0)
 const spin=2*Math.PI*rng(1531009+h)()
 turn(f,spin,[0,1,2,3,4,5,6])
 wait(f,4096)
 assert.deepEqual(read(f),request)
 const post=audit(s,g,layout,old)
 return {...prep,f,h,a:A.k,b:B.k,fav:first[1],A,B,second:second[0],spin,post,mark}
}
