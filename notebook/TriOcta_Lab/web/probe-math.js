// Read-only observations on saved samples. A world has three [x,y,z,vx,vy,vz] records per step.
export const DEG=180/Math.PI
const clamp=x=>Math.max(-1,Math.min(1,x))
const wrap=(d,period=360)=>d-period*Math.floor((d+period/2)/period)
const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
export const defaults={after:400,G:1,turn:15,floor:1e-10,wall:'fold',sub:2,n:1200}
export function input(buf,archive=true){
  const a=new Float64Array(buf),stride=archive?46:10,start=archive?0:18,n=(a.length-start)/stride
  if(!Number.isInteger(n)||n<2)throw Error('Invalid receiver recording.')
  return {a,stride,start,n,initial:a.slice(archive?10:0,archive?28:18)}
}
function columns(names,n){
  return Object.fromEntries(names.split(' ').map(k=>[k,new Float64Array(n).fill(NaN)]))
}
export function gates(raw,config){
  const {a,stride,start}=raw,n=Math.min(config.n,raw.n)
  const s=columns('t q stage norm turn C M J cause eligible count last',n)
  let count=0,last=0,on=0
  for(let i=0;i<n;i++){
    const j=start+i*stride
    s.t[i]=a[j];s.q[i]=a[j+1];s.stage[i]=a[j+2];s.norm[i]=Math.hypot(a[j+3],a[j+4],a[j+5])
    s.J[i]=a[j+6];s.C[i]=a[j+8];s.M[i]=a[j+9]
    const test=i>0&&Math.min(s.norm[i],s.norm[i-1])>=config.floor
    s.eligible[i]=+test
    if(test){
      let dot=0
      for(let k=j+3;k<=j+5;k++)dot+=a[k]/s.norm[i]*(a[k-stride]/s.norm[i-1])
      s.turn[i]=Math.acos(clamp(dot))*DEG
    }
    s.cause[i]=(i&&s.stage[i]!==s.stage[i-1]?1:0)+(test&&s.turn[i]>config.turn?2:0)
    if(s.cause[i]){count++;last=i;if(count===config.after)on=i}
    s.count[i]=count;s.last[i]=last
  }
  return {...s,n,on,end:last,resets:count}
}
function acceleration(w,G,acc){
  acc.fill(0)
  for(let i=0;i<12;i+=6)for(let j=i+6;j<18;j+=6){
    const x=w[j]-w[i],y=w[j+1]-w[i+1],z=w[j+2]-w[i+2],r=x*x+y*y+z*z+.0001
    const f=G*(1/(r*Math.sqrt(r)))
    for(let k=0;k<3;k++){
      const a=f*(w[j+k]-w[i+k]);acc[i+k]+=a;acc[j+k]-=a
    }
  }
}
// Fold any overshoot and reflect the matching velocity once for each face crossed.
export function reflect(w,k,wall){
  const x=w[k]
  if(Math.abs(x)<=1)return
  if(wall==='once'){
    w[k]=2*Math.sign(x)-x;w[k+3]*=-1;return
  }
  const m=Math.ceil((Math.abs(x)-1)/2),s=m%2?-1:1
  w[k]=s*(x-2*m*Math.sign(x));w[k+3]*=s
}
export function advance(w,dt,G,wall,acc){
  // Historical order: both Verlet kicks, then the wall map.
  if(G)acceleration(w,G,acc)
  for(let j=0;j<18;j+=6)for(let k=j;k<j+3;k++){
    w[k]=w[k]+w[k+3]*dt+(G ? .5*acc[k]*dt*dt:0)
  }
  if(G){
    const old=acc.subarray(0,18),next=acc.subarray(18)
    acceleration(w,G,next)
    for(let j=0;j<18;j+=6)for(let k=j;k<j+3;k++)w[k+3]+=.5*(old[k]+next[k])*dt
  }
  for(let j=0;j<18;j+=6)for(let k=j;k<j+3;k++)reflect(w,k,wall)
}
function reset(w,q){
  for(let b=0;b<3;b++){
    const theta=2*Math.PI*q/12+2*Math.PI*b/3
    w[6*b+3]=.2*Math.cos(theta);w[6*b+4]=.2*Math.sin(theta);w[6*b+5]=0
  }
}
export function extent(w,j=0){
  let v=0
  for(let k=j;k<j+18;k+=6)v=Math.max(v,Math.abs(w[k]),Math.abs(w[k+1]),Math.abs(w[k+2]))
  return v
}
export function heading(w,j=0){
  return Math.hypot(w[j+3],w[j+4])>0?Math.atan2(w[j+4],w[j+3])*DEG:NaN
}
export function measure(w,j,q){
  const angles=[heading(w,j),heading(w,j+6),heading(w,j+12)]
  let x=0,y=0,hits=0,six=0,twelve=0,space=0
  for(let b=0;b<3;b++){
    const a=angles[b],goal=q*30+120*b,k=j+b*6
    x+=Math.cos(3*a/DEG)/3;y+=Math.sin(3*a/DEG)/3
    six+=Math.abs(wrap(a,60))<=10;twelve+=Math.abs(wrap(a,30))<=10
    hits+=Math.abs(wrap(a-goal))<=10
    space+=(w[k+3]*Math.cos(goal/DEG)+w[k+4]*Math.sin(goal/DEG))/Math.hypot(w[k+3],w[k+4],w[k+5])>=Math.cos(10/DEG)
  }
  const mag=Math.hypot(x,y),gap=Math.abs(Math.abs(x)-Math.abs(y))
  const cls=gap>1e-12?(Math.abs(x)>Math.abs(y)?(x>0?0:2):(y>0?1:3)):-1
  const delta=mag>1e-12?wrap(Math.atan2(y,x)*DEG-90*q)/3:NaN
  let err=Infinity
  for(const perm of perms){
    let d=0
    for(let b=0;b<3;b++)d=Math.max(d,Math.abs(wrap(angles[b]-q*30-120*perm[b])))
    err=Math.min(d,err)
  }
  return {angles,cls,mag,gap,delta,err,six,twelve,hits,space}
}
function makeWorld(raw,s,p,gravity){
  const w=raw.initial.slice(),path=new Float64Array(18*s.n),acc=new Float64Array(36)
  path.set(w)
  let exit=0
  for(let i=1;i<s.n;i++){
    if(s.cause[i])reset(w,s.q[i])
    const active=gravity&&s.on&&i>=s.on,sub=active?p.sub:1
    const dt=(s.t[1]-s.t[0])/sub
    for(let n=0;n<sub;n++){
      advance(w,dt,active?p.G:0,p.wall,acc)
      if(!exit&&extent(w)>1)exit=i
    }
    path.set(w,i*18)
  }
  return {path,exit}
}
function savedWorld(raw,index){
  const path=new Float64Array(18*raw.n)
  for(let i=0;i<raw.n;i++){
    const j=46*i+10+18*index
    for(let k=0;k<18;k++)path[i*18+k]=raw.a[j+k]
  }
  return {path,exit:0}
}
function newGroup(){
  return {n:0,correct:0,shape:0,ambiguous:0,hits:0,six:0,twelve:0,space:0,first:0}
}
function tally(g,m,q,i){
  g.n++;g.first||=i
  g.correct+=m.cls===q%4;g.shape+=m.err<=10;g.ambiguous+=m.cls<0
  for(const k of ['hits','six','twelve','space'])g[k]+=m[k]
}
function assess(world,s,gravity){
  const {path}=world,n=s.n,stats=columns('extent cls mag err delta dv',n)
  const events=newGroup(),lag=Array.from({length:121},newGroup)
  for(let i=1;i<n;i++){
    const j=i*18,q=s.q[s.last[i]],m=measure(path,j,q)
    for(const key of ['cls','mag','err','delta'])stats[key][i]=m[key]
    stats.extent[i]=extent(path,j)
    if(stats.extent[i]>1&&(!world.exit||i<world.exit))world.exit=i
    if(i>1){
      let max=0
      for(let k=j+3;k<j+18;k+=6)max=Math.max(max,Math.hypot(path[k]-path[k-18],path[k+1]-path[k-17],path[k+2]-path[k-16]))
      stats.dv[i]=max
    }
    if(world.exit&&i>=world.exit)continue
    if(s.cause[i])tally(events,m,q,i)
    if(!s.last[i]||(gravity&&(!s.on||s.last[i]<s.on)))continue
    const l=i-s.last[i]
    if(l<lag.length)tally(lag[l],m,q,i)
  }
  return {...world,...stats,events,lag}
}
export function build(raw,cfg,original){
  const p=original?{...defaults,wall:'once',sub:1,n:raw.n}:cfg
  const s=gates(raw,p)
  const worlds=[false,true].map(g=>assess(original?savedWorld(raw,+g):makeWorld(raw,s,p,g),s,g))
  return {s,p,worlds,original}
}

// Independent release. Start with the stored post-step velocities. Never issue another reset.
export function release(initial,q,dt,G,steps,sub,wall='fold'){
  const w=initial.slice(),acc=new Float64Array(36)
  const trace=columns('cls mag err delta extent match',steps+1)
  const fine=new Float64Array(steps*sub+1).fill(NaN)
  let exit=-1,loss=-1,back=-1,firstFine=-1,fineReturn=-1
  const path=new Float64Array(18*(steps+1))
  for(let i=0;i<=steps;i++){
    for(let k=1;i&&k<=sub;k++){
      advance(w,dt/sub,G,wall,acc)
      if(extent(w)>1){exit=i;break}
      const vote=measure(w,0,q)
      fine[(i-1)*sub+k]=vote.delta
      if(fineReturn<0){
        const ok=vote.cls===q%4
        if(firstFine<0&&!ok)firstFine=(i-1)+k/sub
        else if(firstFine>=0&&ok)fineReturn=(i-1)+k/sub
      }
    }
    if(exit>=0)break
    const m=measure(w,0,q)
    fine[i*sub]=m.delta
    path.set(w,18*i)
    for(const key of ['cls','mag','err','delta'])trace[key][i]=m[key]
    trace.extent[i]=extent(w)
    trace.match[i]=+(m.cls===q%4)
    if(!trace.match[i]&&loss<0)loss=i
    if(!trace.match[i]&&firstFine<0)firstFine=i
    if(trace.match[i]&&loss>=0&&back<0)back=i
  }
  return {trace,path,fine,sub,wall,loss,firstFine,fineReturn,exit,back,steps,q,dt,G}
}
export function study({initial,q,dt,G,steps=120,sub=16,prepare}){
  const list=[...new Set([1,2,4,8,16,32,64,128,256,512,1024,sub])].sort((a,b)=>a-b)
  const trials=list.map(k=>{
    if(!prepare)return release(initial,q,dt,G,steps,k)
    const w=prepare.start.slice(),acc=new Float64Array(36)
    for(const sector of prepare.sectors){
      reset(w,sector)
      for(let j=0;j<k;j++)advance(w,dt/k,G,'fold',acc)
    }
    return release(w,q,dt,G,steps,k)
  })
  const control=release(initial,q,dt,0,steps,1)
  const once=release(initial,q,dt,G,steps,1,'once')
  const summary=[...trials,control,once].map(({path,trace,fine,...r})=>r)
  return {trials,once,control,summary,prepared:!!prepare}
}
