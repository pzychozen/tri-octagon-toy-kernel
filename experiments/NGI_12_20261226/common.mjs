import {readFileSync,writeFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
import {instrument} from './geometry.mjs'
export const read=f=>readFileSync(new URL(f,import.meta.url),'utf8')
export const hash=s=>createHash('sha256').update(s).digest('hex')
export const source='../../notebook/043_Monster_Cube/geometry.json'
export const raw=read(source),mesh=JSON.parse(raw),G=instrument(mesh)
export function emit(f,data){
  const opt=process.env.PAIR_VERIFY
  if(opt)assert.equal(read(f),data,'Mismatch in '+f)
  else writeFileSync(new URL(f,import.meta.url),data)
  console.log(opt?'Verified':'Wrote',f,data.length)
}
export const csv=(file,rows)=>{
 const fields=Object.keys(rows[0])
 emit(file+'.csv',[fields.join(','),...rows.map(r=>fields.map(f=>r[f]).join(','))].join('\n')+'\n')
}
export const json=(file,obj)=>emit(file+'.json',JSON.stringify(obj,null,2)+'\n')
export const mean=a=>a.reduce((x,y)=>x+y,0)/a.length
export const se=a=>Math.sqrt(mean(a.map(v=>(v-mean(a))**2))/(a.length-1))
export const rng=seed=>()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed/4294967296}
export function shuffle(arr,u){
 let a=[...arr]; for(let i=a.length-1;i>0;i--){const j=Math.floor(u()*(i+1));[a[i],a[j]]=[a[j],a[i]]}
 return a
}
