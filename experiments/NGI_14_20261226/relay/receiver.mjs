// NGI 14. Only the actual spring measurements enter infer().
// Keep the NGI 13 introduction and delivery clocks, including the surviving B0.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {orders,prepare,live,rules,wrap} from '../../NGI_09_20261225/six/six.mjs'
import {make,startRows,advance} from '../../NGI_05_20261225/continuous/receiver.mjs'
import {move,local} from '../../NGI_08_20261225/reader.mjs'
import {link,springSignal} from '../../NGI_07_20261225/gate/spring.mjs'
import {startAngle,mod,pattern,decode} from '../../NGI_13_20261226/orientation/receiver.mjs'
import {P,free,states,unit,TAU,rng,zero,label,read,list,shuffle,sum} from '../../NGI_13_20261226/common.mjs'
import {panelMap,readPanels} from '../../../notebook/TriOcta_Lab/web/portal-panel.js'
import {frame} from '../../../notebook/TriOcta_Lab/web/cube-math.js'
import {planes} from '../../NGI_13_20261226/stream/wire.mjs'
const mesh=JSON.parse(readFileSync(new URL('../../../notebook/043_Monster_Cube/geometry.json',import.meta.url)))
const map=panelMap(frame({vertices:mesh.shell,faces:mesh.faces}))
const {abs,max,min,hypot,atan2,acos}=Math
export {orders}
export const bank=read('teachers.csv').trim().split('\n').slice(1).map(l=>l.split(',').map(Number))
export const assignment=shuffle(list(192,i=>i%12),rng(71205821))
export const third=TAU/3
const pairs=[[0,1],[2,3],[4,1],[5,1],[6,3]],group=[2,3,6]
export function protectedRead(f){
 return pairs.map(([i,j])=>{const p=readPanels([f[i],f[j]],map);assert(p.valid);return p.fromPower})
}
export const angleChange=(f,old)=>max(...protectedRead(f).map((x,i)=>abs(wrap(x-old[i]))))
export function wait(f,n){
 for(const s of f)for(let t=0;t<n;t++)free(s,'Z')
 assert(f.every(s=>s.m===0))
}
// A second sender from the same prescription as six.prepare(), with no
// additional receiver prepared. The receiving pair is inherited in place.
function nextSender(seed,w){
 const s=make('fixed',startRows(seed,1)[0],.7)
 advance(s,256);move(s.pair[0],w-local(s.pair))
 return s.pair
}
export function capture(row,index,full,reuse=null){
 const [h,,,,,,tu,tv]=row,o=orders[index]
 const w=rng(779911+541*h)()*TAU,seed=987331+13*h
 const [a,b]=reuse?[nextSender(seed,w),[reuse[2],reuse[3]]]:prepare(w,seed)
 // Five other occupied receiver faces. Their free evolution is uncoupled and
 // can be evaluated in batches through the same number of elapsed updates.
 const rand=rng(4109701+11*h)
 const other=reuse?[reuse[0],reuse[1],...reuse.slice(4)]:full?list(5,()=>{
   const s=P.copy(states[1][Math.floor(4*rand())]);P.transform(s,'turn',TAU*rand());return s
 }):[]
 if(!reuse)wait(other,384)
 const f=reuse??(full?[other[0],other[1],...b,...other.slice(2)]:null)
 const old=full?protectedRead(f):null
 const header=live(a,b,rules.half,{...o,threshold:1e-8})
 const train=pattern([tu,tv],startAngle(o),o.direction),bits=[]
 for(let n=0;n<360;n++){
   const enabled=train.some(z=>mod((n+.5)/360-z.rise)<z.length)
   const {h,v}=b[0];link(a[0],b[0],enabled,'spring');free(a[1],'Z');free(b[1],'Z')
   bits.push(abs(springSignal(h,v,b[0].v,b[0].z))>1e-8)
 }
 wait(other,960+360)
 if(full){assert.equal(f[2],b[0]);assert(angleChange(f,old)<1e-9)}
 return {header,bits,f,old}
}
// A complete frame can contain an opening split across its ends. The NGI 13
// segmenter joins it circularly. A genuinely incomplete frame is refused.
export function infer(header,bits,error=7){
 if(bits.length!==360||!bits.every(x=>typeof x==='boolean'))return {reason:'frame'}
 const r=decode(header,bits)
 if(r.reason!=='ok')return r
 const [a,b]=r.ticks.toSorted((a,b)=>a-b)
 return {...r,margin:b-a,k:r.ticks.indexOf(a),reason:a===b?'tie':b-a<=2*error?'uncertain':'ok'}
}
// Cross reads a NEW edge between the two existing relative-angle components.
// Its 3 powers are proportional to a constant plus Re(A3 conj(A1) conj(u_j)).
function unique(scores){
 const [a,b]=scores.toSorted((x,y)=>y-x)
 return a-b>1e-10?scores.indexOf(a):-1
}
export function chart(f){
 const x=sum(f[3].x),y=sum(f[3].y)
 return unique(map.weights.map(([u,v])=>x*u+y*v))
}
export function bridge(f,uncertainty=0){
 const p=readPanels([f[3],f[1]],map)
 if(!p.valid)return -1
 const k=unique(p.powers)
 // With a certified bound on differential slip, refuse an unresolved sector.
 if(k<0||third/2-abs(wrap(p.fromPower-k*third))<=uncertainty+1e-12)return -1
 return k
}
export const counter=f=>mod(f[2].counter-f[3].counter,3)
export const turn=(f,theta,g=group)=>{for(const i of g)P.transform(f[i],'turn',theta)}
const chartKinds=['chart','agree'], countKinds=['counter','agree']
export function store(f,r,kind){
 if(r.reason!=='ok')return null
 const {k,w}=r
 let spin=0,step=0
 if(kind==='copy'){
   const t=atan2(w[1],w[0]),g=acos(min(1,hypot(...w)/.75))
   for(const s of [-1,1]){
     const x=P.copy(f[2]);P.transform(x,'turn',t+s*g);f.push(x)
   }
 }
 if(chartKinds.includes(kind)||kind==='bridge'){
   const prior=kind==='bridge'?bridge(f):chart(f)
   if(prior<0)return null
   spin=mod(k-prior+1,3)-1
   turn(f,spin*third)
 }
 if(countKinds.includes(kind)){
   step=4*mod(k-counter(f),3)
   f[2].counter=mod(f[2].counter+step,12)
 }
 // spin and step are diagnostic log fields. Only the explicit control keeps k.
 return {spin,step,explicit:kind==='trit'?k:null}
}
export function observe(f,kind,explicit){
 if(kind==='trit')return explicit
 if(kind==='chart')return chart(f)
 if(kind==='bridge')return bridge(f)
 if(kind==='counter')return counter(f)
 if(kind==='agree')return chart(f)===counter(f)?counter(f):-1
 if(kind==='copy'||kind==='uniform')return -1
 throw Error(kind)
}
const avoid=list(3,i=>planes(label(i).map(x=>-x)))
const flat=planes(zero)
export function copyRead(f){
 const y=P.angle(f[2]),a=unit(P.angle(f[7])-y),b=unit(P.angle(f[8])-y)
 return a.map((x,i)=>.375*(x+b[i]))
}
export const maskFor=(f,kind,k)=>kind==='copy'?planes(copyRead(f)):k===-1?flat:avoid[k]
