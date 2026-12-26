import {C,avg,arcs,TAU,world,rng,list,shuffle,copySchedule,order,csv,rot,best,zero,G,W} from './common.mjs'
export function bank(seed,n=192,split){
 const orderings=shuffle(list(n,k=>k%6),rng(seed+3214))
 return orderings.map((j,h)=>{
   const fav=j%3,dir=j<3?1:-1,p=world(fav,dir,split),mount=rng(seed+293651*h+364)()*TAU
   return {h,fav,dir,p,mount,seed:seed+h*84511+5}
 })
}
export function contact({p,mount,seed},turns=24){
 const u=rng(seed)
 let w=zero
 for(let t=0;t<turns;t++){
   const batch=[]
   for(let i=0;i<24;i++){
     let x
     do{x=u()*TAU}while(1.75*u()>1+w[0]*Math.cos(x)+w[1]*Math.sin(x))
     const route=order(p,u()),psi=arcs[route].center
     const ok=Math.abs(G.mod(x+mount-psi+Math.PI,TAU)-Math.PI)<W/2
     batch.push([x,+(u()<(ok?.95:.05))])
   }
   w=C.update(w,batch)
 }
 return rot(w,mount)
}
export function record(r,t){
 const {h,fav,dir,p,mount}=r,{held,counts,v,now}=copySchedule(t,h)
 return {h,fav,dir,p0:p[0],p1:p[1],p2:p[2],tu:t[0],tv:t[1],u:held[0],v:held[1],longest:best(counts),n0:counts[0],n1:counts[1],n2:counts[2],scalarU:v[0],scalarV:v[1],nowU:now[0],nowV:now[1],mount}
}
if(process.argv[1]?.endsWith('teachers.mjs')){
 const rows=bank(1823017).map(r=>record(r,contact(r)))
 csv('teachers',rows)
 console.log('longest is favorite',rows.filter(r=>r.fav===r.longest).length)
}
