import {readFileSync} from 'node:fs'
const {bank}=JSON.parse(readFileSync(new URL('../../NGI_05_20261225/continuous/results/design.json',import.meta.url)))
export function bankData(){
 const cases=[]
 for(const b of bank)for(let mask=0;mask<16;mask++){
  const y=b.axes.map((_,k)=>(mask>>k)&1?-1:1)
  const angles=b.axes.map(([x,t],k)=>Math.atan2(t*y[k],x*y[k])).sort((a,b)=>a-b)
  if(!angles.some((t,k)=>(angles[k+1]??angles[0]+2*Math.PI)-t>Math.PI+1e-10))continue
  for(const j of [0,1])cases.push({b,y,j})
 }
 return cases
}
