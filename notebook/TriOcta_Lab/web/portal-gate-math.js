// 042 × 043 × 044. No native state and no scalar receiver from the 044 positive control.
import {portalPhysics as P,target} from './portal-math.js'
import {gate} from './inner-gate.js'
export const lags=[0,1,4,16,60,128,256]
export const carriers={whole:'Intact B',reset:'Restore twin',norm:'Norm only',shape:'Relative amplitudes',
  phases:'All phases',relative:'Relative phases · ch 0',normalized:'Normalized triad',osc:'Oscillators only',
  shell:'Shell h and v',h:'Position only',v:'Velocity only',m:'Accumulator only',common:'Common phase only',
  remove:'Remove common phase',noNorm:'Remove norm',noPhases:'Remove phases',swap:'Swap 0 ↔ 2',
  shapeSwap:'Shape · swap 0 ↔ 2',coSwap:'Shape · swap with k'}
export const modes={H:'Historical smoother',Z:'Clamped to zero',I:'Instant product'}
export const links={gate:'Geometric gate',blocked:'Blocked',open:'Always during write',gain:'Gain only',spring:'Spring only',
  left:'Hold 28.5° · flag 2',right:'Hold 31.5° · flag 14',late:'Late · 60 then 7',early:'Shift 30° · 7 then 60'}
export const fields={norm:'Norm N',ratio:'Log ratio',h:'Position h',v:'Velocity v',phase:'Common phase',m:'Accumulator',j:'Signed product'}
export const standard=()=>({a:'H',b:'Z',message:'phase',width:7,s:.84,route:'gate',pair:410,beta:0,ac:-1,bc:-1})
const list=(n,f)=>Array.from({length:n},(_,i)=>f(i))
export function schedule(F,p){
  const pose=p.route==='left'||p.route==='right',shift=p.route==='early',long=shift||p.route==='late'
  const n=long?67:p.width,deg=pose?0:long||n===7?.5:3.4/n
  const start=pose?(p.route==='left'?28.5:31.5):long?-1.5:30-(n-1)*deg/2
  const steps=list(n,i=>{
    const theta=start+deg*i,q=gate(F,p.s,theta),panel=q.panels[0]
    const physical=!!panel.count
    const mask=shift?!!gate(F,p.s,theta+30).panels[0].count:physical
    const enabled=p.route==='open'||(p.route!=='blocked'&&mask)
    return {i,theta,physical,enabled,flags:q.panels.map(a=>a.active),peak:panel.peak}
  })
  const first=steps.findIndex(x=>x.enabled),last=steps.findLastIndex(x=>x.enabled)
  // The shifted control has 60 additional free ticks before the common scoring point.
  return {n,start,deg,steps,first,last,stop:last<0?n:last+1,count:steps.filter(x=>x.enabled).length}
}
export function prepared(side,off,c,mode){
  const s=P.birth(side==='A'?1:-1,side==='A'?off:-off,false)
  s.counter=c
  for(let i=0;i<500;i++)P.step(s,0,0,.8,mode)
  s.h=target/2;s.v=0
  for(let i=0;i<3000;i++)free(s,mode)
  return s
}
export function preparePair(p,row){
  const [x,y,i,j]=row
  return [prepared('A',x,p.ac<0?i:p.ac,p.a),prepared('B',y,p.bc<0?j:p.bc,p.b)]
}
function spread(b,beta){
  const s=P.copy(b)
  for(const i of [0,2]){
    const a=beta*(1-i),x=b.x[i],y=b.y[i]
    s.x[i]=x*Math.cos(a)-y*Math.sin(a);s.y[i]=x*Math.sin(a)+y*Math.cos(a)
  }
  return s
}
export function free(s,mode,coSwap=false){
  P.step(s,0,-.30*(s.h-target),.8,mode,coSwap?[1.24,1.08,1]:undefined)
}
export function measure(s){
  return {norm:P.norm(s),ratio:P.ratio(s),h:s.h,v:s.v,phase:P.angle(s),m:s.m,j:P.J(s)}
}
function snapshot(s){return {...P.copy(s),...measure(s)}}
export function write(pair,p,plan,sign,record=false,tape=null){
  let a=P.copy(pair[0])
  const b=spread(pair[1],p.beta),rows=[],inputs=[]
  P.transform(a,p.message==='phase'?'turn':'scale',sign*(p.message==='phase'?.025:.01))
  for(const step of plan.steps){
    if(step.i===plan.stop)a=null
    const rho=a?P.rho(a):null,prox=a?P.gate(a.h):null
    const gain=tape?tape[step.i].gain:step.enabled&&p.route!=='spring'?.03*prox*P.gate(b.h)*(rho-.5):0
    const force=tape?tape[step.i].force:step.enabled&&p.route!=='gain'?-.1*(b.h-target)*prox:0
    if(record){
      inputs.push({rho,prox,gain,force})
      rows.push({a:a?snapshot(a):null,b:snapshot(b)})
    }
    if(a)free(a,p.a)
    P.step(b,gain,-.30*(b.h-target)+force,.8,p.b)
  }
  return {b,rows,inputs}
}
export function transplant(s,t,key){
  if(key==='whole')return P.copy(s)
  if(key==='swap')return P.swap02(s)
  if(key==='common'||key==='remove'){
    const y=P.copy(key==='common'?t:s)
    P.transform(y,'turn',(key==='common'?1:-1)*(P.angle(s)-P.angle(t)))
    return y
  }
  if(key==='shapeSwap'||key==='coSwap')return P.swap02(P.mix(s,t,2))
  const mask={norm:1,shape:2,phases:12,relative:8,normalized:14,osc:15,noNorm:14,noPhases:3}[key]
  const y=mask?P.mix(s,t,mask):P.copy(t)
  for(const field of ['h','v','m']){
    if(key===field||key==='shell'&&field!=='m'||key==='noNorm'||key==='noPhases')y[field]=s[field]
  }
  return y
}
export function episode(F,p,row,tail=256){
  const plan=schedule(F,p),base=preparePair(p,row)
  const cases=[-1,0,1].map(sign=>{
    const {b,rows,inputs}=write(base,p,plan,sign,true)
    for(let i=0;i<=tail;i++){
      rows.push({a:null,b:snapshot(b)})
      if(i<tail)free(b,p.b)
    }
    return {sign,rows,inputs}
  })
  return {plan,cases,tail,row,settings:{...p}}
}
function delta(v,w){
  return Object.fromEntries(Object.keys(fields).map(k=>[k,v[k]-w[k]]))
}
export function isolated(E,key,lag=E.tail){
  const {plan,cases,settings:p}=E,rows=cases.map(q=>q.rows[plan.n].b)
  const [minus,plus]=[0,2].map(i=>transplant(rows[i],rows[1],key)),trace=[]
  for(let i=0;i<=lag;i++){
    trace.push(delta(measure(plus),measure(minus)))
    if(i<lag)for(const s of [minus,plus])free(s,p.b,key==='coSwap')
  }
  return trace
}
// Keep delivered numeric inputs identical across all layouts, even at different B proximity.
export function orientations(E){
  const {plan,cases,settings:p}=E,base=preparePair(p,E.row)
  return [-.6,-.3,-.1,0,.1,.3,.6].map(beta=>{
    const states=[0,2].map(i=>write(base,{...p,beta},plan,cases[i].sign,false,cases[i].inputs).b)
    const points=[]
    for(let lag=0;lag<=E.tail;lag++){
      if(lag<E.tail&&!lags.includes(lag)&&lag!==1024){for(const s of states)free(s,p.b);continue}
      points.push({lag,...delta(measure(states[1]),measure(states[0]))})
      if(lag<E.tail)for(const s of states)free(s,p.b)
    }
    return {beta,points}
  })
}
export function trace(E,ref=0){
  const [plus,minus]=ref===0?[2,0]:ref>0?[2,1]:[0,1]
  return E.cases[plus].rows.map((r,i)=>delta(r.b,E.cases[minus].rows[i].b))
}
export const features={standard:'N, log ratio, h, v',shell:'Position + velocity',position:'Position',velocity:'Velocity',oscillators:'Norm + log ratio',
  ratio:'Log ratio',without_ratio:'N, h, v',shuffle:'Shuffled messages'}
const dims={standard:[0,1,2,3],shell:[2,3],position:[2],velocity:[3],oscillators:[0,1],ratio:[1],without_ratio:[0,2,3],shuffle:[0,1,2,3]}
export function samples(pair,p,plan,sign){
  const {b}=write(pair,p,plan,sign)
  const out=[]
  for(let tick=0;tick<=256;tick++){
    if(lags.includes(tick))out.push([P.norm(b),P.ratio(b),b.h,b.v])
    if(tick<256)free(b,p.b)
  }
  return out
}
function distance(ref,x){
  const top=[],dist=[]
  for(const r of ref){
    let d=0
    for(let j=0;j<x.length;j++)d+=(r[j]-x[j])**2
    if(dist.length===4&&d>=dist[3])continue
    let i=0;while(i<dist.length&&dist[i]<=d)i++
    top.splice(i,0,r);dist.splice(i,0,d)
    if(dist.length>4){dist.pop();top.pop()}
  }
  let best=Infinity
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
    const u=top[i],v=top[j]
    let a=0,b=0,d=0
    for(let k=0;k<x.length;k++){a+=(x[k]-u[k])*(v[k]-u[k]);b+=(v[k]-u[k])**2}
    const t=Math.max(0,Math.min(1,a/Math.max(1e-60,b)))
    for(let k=0;k<x.length;k++)d+=((u[k]-x[k])+t*(v[k]-u[k]))**2
    best=Math.min(best,d)
  }
  return Math.sqrt(best)
}
function random(seed){
  return ()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed+.5)/4294967296}
}
export function classify(batch,which,noise,seed){
  const rng=random(seed),gauss=()=>Math.sqrt(-2*Math.log(rng()))*Math.cos(2*Math.PI*rng())
  const ids=dims[which],pick=v=>ids.map(i=>v[i])
  const flipped=new Set()
  if(which==='shuffle'){
    for(let k=0;k<16;k++){
      const block=list(32,i=>256+16*i+k)
      for(let i=31;i>=16;i--){
        const j=Math.floor(rng()*(i+1))
        flipped.add(block[j]);block[j]=block[i]
      }
    }
  }
  return lags.map((lag,t)=>{
    const cal=list(4,()=>[[],[]])
    for(const o of batch.slice(0,256))for(const j of [0,1])cal[(o.clock+lag)%4][j].push(pick(o.samples[j][t]))
    let right=0,wrong=0,tie=0
    const points=[]
    for(let i=256;i<768;i++){
      const o=batch[i],residue=(o.clock+lag)%4,ref=cal[residue]
      for(const j of [0,1]){
        const raw=o.samples[flipped.has(i)?1-j:j][t],v=pick(raw).map(a=>a+noise*gauss())
        const margin=(distance(ref[0],v)-distance(ref[1],v))/2
        const signed=(2*j-1)*margin
        if(Math.abs(signed)<=1e-12)tie++;else if(signed>0)right++;else wrong++
        points.push({pair:i,sign:2*j-1,residue,h:raw[2],v:raw[3],measurement:v,margin})
      }
    }
    const accuracy=(right+.5*tie)/1024,err=Math.sqrt(Math.log(40)/1024)
    return {lag,right,wrong,tie,accuracy,lo:Math.max(0,accuracy-err),hi:Math.min(1,accuracy+err),points}
  })
}
