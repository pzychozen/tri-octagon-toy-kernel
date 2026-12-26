import {writeFileSync} from 'node:fs'
export const out=process.env.ELEVEN_OUT||'.'
export function rng(seed){
 let x=seed>>>0
 return ()=>{
  x=(x+0x6D2B79F5)>>>0
  let z=x;z=Math.imul(z^(z>>>15),z|1)
  z^=z+Math.imul(z^(z>>>7),z|61)
  return ((z^(z>>>14))>>>0)/4294967296
 }
}
export const sum=(rows,f=x=>x)=>rows.reduce((v,r)=>v+f(r),0)
export const mean=(rows,f)=>sum(rows,f)/rows.length
export function se(rows,f=x=>x){
 const m=mean(rows,f)
 return Math.sqrt(sum(rows,r=>(f(r)-m)**2)/(rows.length*(rows.length-1)))
}
export const save=(name,o)=>writeFileSync(out+'/'+name+'.json',JSON.stringify(o,null,2)+'\n')
export function csv(name,rows){
 const fields=Object.keys(rows[0])
 writeFileSync(out+'/'+name+'.csv',[fields,...rows.map(r=>fields.map(k=>r[k]))].join('\n')+'\n')
}
