// Two ternary cells on occupied faces. Inner pair first, outer pair second.
// No writer caches its inputs. The read boundary is the current array of seven faces.
import assert from 'node:assert/strict'
import {writeFileSync,readFileSync} from 'node:fs'
import {P,free,states,rng,list,sum,TAU} from '../NGI_13_20261226/common.mjs'
export {P,free,rng,list,sum,states}
export const trits=[0,1,2],third=TAU/3,outer=[2,3,6],mod=(i,m=3)=>((i%m)+m)%m
export const codes=list(9,i=>[Math.floor(i/3),i%3])
export const copy=f=>f.map(P.copy)
export function emit(file,data){
 const path=new URL(file,import.meta.url)
 if(process.env.VERIFY14)assert.equal(readFileSync(path,'utf8').replaceAll('\r','')===data,true,'Diff '+file)
 else writeFileSync(path,data)
}
export function csv(file,rows){
 const keys=Object.keys(rows[0])
 emit(file+'.csv',[keys.join(','),...rows.map(r=>keys.map(k=>{
  const x=r[k];assert(x!=null&&!String(x).includes(',')&&(typeof x!=='number'||Number.isFinite(x)));return x
 }).join(',')),''].join('\n'))
}
export const axes=trits.map(j=>[Math.cos(third*j),Math.sin(third*j)])
export const sectors=(f,i=3)=>{
 const x=sum(f[i].x),y=sum(f[i].y),r=Math.hypot(x,y)
 if(!(r>1e-10&&Number.isFinite(r)))return -1
 const scores=axes.map(([a,b])=>(a*x+b*y)/r),rank=trits.toSorted((i,j)=>scores[j]-scores[i])
 return scores[rank[0]]-scores[rank[1]]>1e-10?rank[0]:-1
}
export function rotate(f,d,ids=outer){for(const i of ids)P.transform(f[i],'turn',d)}
export function branch(f,i){
 const a=f[i].counter,b=f[3].counter
 return [a,b].every(x=>Number.isInteger(x)&&x>=0&&x<12)?mod(a-b):-1
}
export function turnTo(f,a,i=3){
 const old=sectors(f,i)
 assert(old>=0&&trits.includes(a))
 if(old!==a)rotate(f,(a-old)*third,i===3?outer:[0,1,4,5])
}
export function setBranch(f,i,b){
 const old=branch(f,i)
 assert((i===2||i===6)&&old>=0&&trits.includes(b))
 f[i].counter=mod(f[i].counter+4*mod(b-old),12)
}
export const bank=['mixed','counters','checked','phases']
// Checked layout keeps the two counter lessons and dedicates phase to their sum.
export function write(f,mode,[a,b]){
 assert(bank.includes(mode)&&trits.includes(a)&&trits.includes(b))
 if(mode==='phases'){turnTo(f,a);turnTo(f,b,1);return}
 if(mode==='mixed')turnTo(f,a)
 else setBranch(f,6,a)
 setBranch(f,2,b)
 if(mode==='checked')turnTo(f,mod(a+b))
}
export function read(f,mode){
 const a=mode==='mixed'||mode==='phases'?sectors(f):branch(f,6),b=mode==='phases'?sectors(f,1):branch(f,2)
 if(a<0||b<0||(mode==='checked'&&sectors(f)!==mod(a+b)))return null
 return [a,b]
}
export function hold(f,n){for(const s of f)for(let i=0;i<n;i++)free(s,'Z')}
export const wrap=t=>Math.atan2(Math.sin(t),Math.cos(t))
export const gaps=f=>[[0,1],[2,3],[4,1],[5,1],[6,3]].map(([i,j])=>wrap(P.angle(f[i])-P.angle(f[j])))
export const drift=(g,f)=>Math.max(...gaps(f).map((a,i)=>Math.abs(wrap(a-g[i]))))
export function prep(seed){
 const u=rng(seed)
 return list(7,()=>{
  const s=P.copy(states[1][Math.floor(u()*4)])
  P.transform(s,'turn',TAU*u())
  s.counter=mod(s.counter+4*Math.floor(u()*3),12)
  return s
 })
}
