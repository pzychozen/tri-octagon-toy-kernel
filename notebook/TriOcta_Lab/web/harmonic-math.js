// Independent observers. No native state or simulated forces enter the ring fits.
import {rad,turn} from './cube-math.js'
import {pose,mod,spinReadout} from './inner-gate.js'
const TAU=Math.PI*2
export const mean=a=>a.reduce((x,y)=>x+y,0)/a.length
export const wrap=x=>mod(x+180)-180
const complex=(re,im)=>({re,im,mag:Math.hypot(re,im),phase:Math.hypot(re,im)<1e-10?null:Math.atan2(im,re)/rad})
export function rotateZ(z,a){
  return complex(z.re*Math.cos(a*rad)-z.im*Math.sin(a*rad),z.re*Math.sin(a*rad)+z.im*Math.cos(a*rad))
}
export function coefficient(samples,m){
  let re=0,im=0
  for(let i=0;i<samples.length;i++){
    const t=m*TAU*i/samples.length
    re+=samples[i]*Math.cos(t); im-=samples[i]*Math.sin(t)
  }
  return complex(re/samples.length,im/samples.length)
}
export const array=(n,fn)=>Array.from({length:n},(_,i)=>fn(i))
export function turnPair(rows){
  const pair=[0,45].map(angle=>rows.find(r=>r.turn===angle)?.modes[3])
  if(pair.some(q=>!Number.isFinite(q?.phase)||!Number.isFinite(q?.mag)))return null
  const [a,b]=pair.map(q=>rotateZ({re:q.mag,im:0},q.phase))
  return {common:complex((a.re+b.re)/2,(a.im+b.im)/2),contrast:complex((a.re-b.re)/2,(a.im-b.im)/2)}
}
export function reference(r,psi,z,order,angle,contrast,fixed){
  return Math.exp(-(r*r+z*z)/64)*(1+contrast*Math.cos(order*(psi-angle*rad))+fixed*Math.cos(4*psi))
}
// Five rings in fixed reference-cell units. Bilinear interpolation in the
// sampling plane keeps z exact. All method comparisons use identical radii.
export function rings({order=4,theta=0,contrast=.35,fixed=0,density=1,z=2,radius=1,method='analytic',count=360}={}){
  const raw=[6,8,10,12,14].map(k=>{
    const r=k*radius
    const field=(x,y)=>reference(Math.hypot(x,y),Math.atan2(y,x),z,order,theta,contrast,fixed)
    const values=array(count,i=>{
      const psi=i*TAU/count
      const x=r*Math.cos(psi),y=r*Math.sin(psi)
      if(method==='analytic')return field(x,y)
      const u=x*density-.5,v=y*density-.5
      const get=(a,b)=>field((a+.5)/density,(b+.5)/density)
      if(method==='nearest')return get(Math.round(u),Math.round(v))
      const a=Math.floor(u),b=Math.floor(v),du=u-a,dv=v-b
      return (1-du)*((1-dv)*get(a,b)+dv*get(a,b+1))+du*((1-dv)*get(a+1,b)+dv*get(a+1,b+1))
    })
    return {r,values,weight:mean(values)}
  })
  const total=raw.reduce((a,v)=>a+v.weight,0),avg=total/raw.length
  const pooled=array(count,i=>raw.reduce((a,v)=>a+v.weight*v.values[i],0)/total)
  const modes=array(12,i=>{
    const m=i+1,lab=coefficient(pooled,m)
    return {m,lab,moving:rotateZ(lab,m*theta),relative:lab.mag/avg}
  })
  return {raw,pooled,modes,avg}
}
export function outlines(F,theta,shell){
  const profiles=[
    {name:'Shell',points:F.panels.flatMap(p=>p.pts),angle:shell},
    {name:'Square',points:[[-1,1],[1,1],[1,-1],[-1,-1]].map(([x,y])=>turn([x,y,0],-60)),angle:shell+theta},
    {name:'Diagonal',points:pose(F,1,0).axes.map(e=>[e[0],e[1],0]).flatMap(e=>[e,e.map(v=>-v)]),angle:shell+theta}]
  return profiles.map(({name,points,angle})=>{
    // Axial support divided by projected circumradius. The six off-axis cube
    // corners are aligned with the positive and negative projected frame axes.
    const radius=Math.max(...points.map(([x,y])=>Math.hypot(x,y)))
    const turned=points.map(p=>turn(p,angle).map(v=>v/radius))
    const values=array(720,k=>{
      const a=k*TAU/720,c=Math.cos(a),s=Math.sin(a)
      let max=-Infinity
      for(const [x,y] of turned)max=Math.max(max,x*c+y*s)
      return max
    })
    return {name,angle,values,points:turned,modes:[3,4,6,12].map(m=>{
      const lab=coefficient(values,m)
      return {m,lab,moving:rotateZ(lab,m*angle)}
    })}
  })
}
export function spinProfiles(F,s,p,flag){
  const samples=array(3600,i=>spinReadout(F,s,i/10,p))
  return ['peak','open','count','contact','size','flag'].map(key=>{
    const values=samples.map(q=>key==='flag'?+q.ids.includes(flag):q[key])
    return {key,values,modes:[3,4,6,12].map(m=>({m,...coefficient(values,m)}))}
  })
}
const integral=(x,y)=>x.slice(1).reduce((a,v,i)=>a+(v-x[i])*(y[i]+y[i+1])/2,0)
export function archive(data,h,n){
  const blocks=data.blocks.filter(b=>b.height===h&&b.n===n)
  const group=mode=>{
    const rows=blocks.filter(b=>b.mode===mode).sort((a,b)=>a.first-b.first)
    const curves=rows.flatMap(b=>b.counts.map(y=>y.map(v=>v/2400)))
    const avg=data.couplings.map((_,i)=>mean(curves.map(c=>c[i])))
    const auc=curves.map(c=>integral(data.couplings,c))
    return {avg,auc,mean:mean(auc),curves}
  }
  const position=group('position'),heading=group('heading')
  return {position,heading,diff:heading.mean-position.mean,
    absolute:mean(heading.auc.map((v,i)=>Math.abs(v-position.auc[i]))),
    matched:new Set(blocks.map(b=>b.targets.join(','))).size===1}
}
export function coverage(targets){
  const a=[...targets].sort((x,y)=>x-y)
  return a.reduce((v,t,i)=>v+Math.min(30,(i===a.length-1?a[0]+360:a[i+1])-t),0)/360
}
// Both readouts share every post-step x,v sample. Preserve body order across time.
export function trajectory(initial,targets,lambda,save=true){
  const [x,v]=initial.map(g=>g.map(r=>[...r]))
  const tracks=[[],[],[]],hits=[[0,0],[0,0],[0,0]],streak=hits.map(()=>[0,0]),longest=hits.map(()=>[0,0])
  function nearest(a){
    let best=1e6
    for(const p of targets){
      const gap=wrap(a-p)
      if(Math.abs(gap)<Math.abs(best))best=gap
    }
    return best
  }
  for(let k=0;k<800;k++){
    const forces=x.map(([u,w])=>{
      const ang=Math.atan2(w,u),q=Math.hypot(u,w)>1e-8?-.4*nearest(ang/rad)*rad:0
      return [-q*Math.sin(ang),q*Math.cos(ang)]
    })
    if(lambda>0)for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
      const dx=x[j][0]-x[i][0],dy=x[j][1]-x[i][1],r=Math.hypot(dx,dy)+1e-6
      const f=lambda/r**3
      forces[i][0]+=dx*f;forces[j][0]-=dx*f
      forces[i][1]+=dy*f;forces[j][1]-=dy*f
    }
    for(let i=0;i<3;i++){
      for(let d=0;d<2;d++){
        v[i][d]+=.02*forces[i][d];x[i][d]+=.02*v[i][d]
      }
      const pos=Math.atan2(x[i][1],x[i][0])/rad,head=Math.atan2(v[i][1],v[i][0])/rad
      const distances=[Math.abs(nearest(pos)),Math.abs(nearest(head))]
      for(let j=0;j<2;j++){
        const ok=distances[j]<=15
        if(ok)hits[i][j]++
        streak[i][j]=ok?streak[i][j]+1:0
        longest[i][j]=Math.max(longest[i][j],streak[i][j])
      }
      if(save)tracks[i].push({tick:k+1,x:[...x[i]],v:[...v[i]],pos,head,distances})
    }
  }
  return {lambda,targets,tracks,hits,longest,lock:[0,1].map(i=>hits.reduce((a,r)=>a+r[i],0)/2400)}
}
export function pairedSweep(initial,targets,couplings){
  const pairs=couplings.map(x=>trajectory(initial,targets,x,false).lock)
  const curves=[0,1].map(j=>pairs.map(row=>row[j]))
  return {curves,auc:curves.map(y=>integral(couplings,y))}
}
