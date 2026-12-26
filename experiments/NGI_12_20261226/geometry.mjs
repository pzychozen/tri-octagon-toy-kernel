// Shared by Node and the standalone viewer. Coordinates are from 043.
export function instrument({shell:V,faces,N}) {
  const ids=Array.from({length:18},(_,i)=>i), rad=Math.PI/180
  const mod=(x,m=360)=>((x%m)+m)%m
  const add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i])
  const dot=([x,y,z],[u,v,w])=>x*u+y*v+z*w
  const norm2=a=>dot(a,a), d2=(a,b)=>norm2(sub(a,b))
  const scale=(a,k)=>a.map(x=>x*k)
  const turn=([x,y,z],t)=>[x*Math.cos(t*rad)-y*Math.sin(t*rad),y*Math.cos(t*rad)+x*Math.sin(t*rad),z]
  const D=Math.sqrt(3)/6
  const cap=t=>1/(2*Math.cos((mod(t,120)-60)*rad))
  const width=(t,c=.84)=>c*cap(t)
  const sites=(t,c=.84,outer=1)=>[...V,...V.map(p=>scale(turn(p,t),width(t,c))),[0,0,0]].map(p=>scale(p,outer))
  const sides=new Map(),near=ids.map(()=>new Set())
  for(const f of faces)f.forEach((a,i)=>{
    const b=f[(i+1)%8], k=18*Math.min(a,b)+Math.max(a,b)
    near[a].add(b);near[b].add(a)
    sides.set(k,1+(sides.get(k)||0))
  })
  const edges=[...sides.keys()].map(k=>[Math.floor(k/18),k%18])
  const seams=edges.filter(([a,b])=>sides.get(18*a+b)===2).sort((a,b)=>a[0]-b[0])
  const groups=seams.map(([a,b])=>[...new Set([a,b,...near[a],...near[b]])].sort((x,y)=>x-y))
  const group=ids.map(i=>groups.findIndex(x=>x.includes(i)))
  const index=(i,j)=>18*i+j, unpack=k=>[Math.floor(k/18),k%18]
  const keys=Array.from({length:324},(_,k)=>k)
  // Offset of the outer material sector from the inner, positive counterclockwise.
  const delta=keys.map(k=>{const [i,j]=unpack(k);return mod(group[i]-group[j],3)})
  const plus=V.map(v=>V.findIndex(w=>d2(turn(v,120),w)<1e-22))
  function nearest(t,c=.84,outer=1) {
    const P=sites(t,c,outer),a=Array(18).fill(Infinity),b=a.slice(),ds=[]
    for(const i of ids)for(const j of ids){
      const d=d2(P[i],P[j+18]);ds.push(d)
      a[i]=Math.min(a[i],d);b[j]=Math.min(b[j],d)
    }
    const tol=1e-12*outer*outer
    const top=keys.filter(k=>{const [i,j]=unpack(k);return ds[k]<=a[i]+tol&&ds[k]<=b[j]+tol})
    const deg=Array(36).fill(0)
    for(const k of top){const [i,j]=unpack(k);deg[i]++;deg[j+18]++}
    return {top,ds,deg}
  }
  // All sites including the center. Boundary-only blockers reported separately.
  function ball(P){
    const open=[],ties=[]
    for(let a=0;a<37;a++)for(let b=a+1;b<37;b++){
      let q=Infinity
      for(let i=0;i<37;i++)if(i!==a&&i!==b){
        q=Math.min(q,dot(sub(P[i],P[a]),sub(P[i],P[b])))
        if(q< -1e-11)break
      }
      if(q>1e-11)open.push([a,b])
      if(Math.abs(q)<=1e-11)ties.push([a,b])
    }
    return {open,ties}
  }
  return {V,faces,N,ids,keys,rad,mod,d2,dot,sub,add,norm2,scale,turn,D,cap,width,sites,edges,seams,groups,group,index,unpack,delta,plus,nearest,ball}
}
