// Added passive circulation, one exclusive packet per launch. One time step = one saved sample.
import {gatePair} from './return-gates.js'
import {signature,compareReturns,shiftChannels} from './return-identity.js'
export const defaults=Object.freeze({mode:'exchange',spin:-1,delay:15,period:12,origin:0,scale:.84,
 offset:30,shared:false,reverse:true,z:'Z_vec',width:82,floor:1e-9,flip:'local',reader:'relative',payload:'own'})
const {PI,cos,sin,hypot,abs,atan2}=Math
const mod=(x,n=360)=>((x%n)+n)%n
export const rad=PI/180,az=j=>90+120*j
export const dist=(a,b)=>abs(mod(a-b+180)-180)
export const label=(side,j)=>(side>0?'U':'L')+'ABC'[j]
// Centers of the six missing triangular faces at the welded seams.
// A wire joins each centroid radially to the matching crown of a larger torus.
export const gaps=[[[7,6,16],[4,5,13],[11,12,17]],[[0,1,15],[3,2,8],[10,9,14]]]
export const gapR=1/Math.sqrt(6)
export const gapH=(1+Math.SQRT1_2-.5)/3
export const R=2*gapR,r=gapH
export function path(o,u){
 // The first and last tenth of the transit are radial bridges.
 const q=Math.max(0,Math.min(1,(u-.1)/.8)),a=(az(o.j)+120*o.spin*q)*rad
 const rho=Math.min(1,Math.max(0,Math.min(u,1-u)*10))*(R-gapR)+gapR+r*sin(PI*q)
 return [rho*cos(a),rho*sin(a),o.side*r*cos(PI*q)]
}
export function readZ(series,t,p){
 const [x,y,z]=[0,1,2].map(j=>series[p.z+j]?.[t])
 const valid=[x,y,z].every(Number.isFinite)&&abs(z)>p.floor&&hypot(x,y)>p.floor
 if(!valid)return {valid:false,side:0,j:-1,angle:null,z:null}
 const angle=mod(atan2(y,x)/rad),j=mod(Math.floor((angle-90+60+1e-10)/120),3)
 return {valid:true,side:Math.sign(z),j,angle,z}
}
const allowed=(sign,mask)=>!!(mask&(sign>0?2:1))
export function simulate(series,opts={},limit=5000){
 const p={...defaults,...opts}
 if(!Number.isInteger(p.delay)||p.delay<1||!Number.isInteger(p.spin)||!(p.period>0))throw Error('Invalid timing')
 const n=Math.max(0,Math.min(series?.t?.length||0,limit)),frames=[],events=[],flips=[],paths=[]
 const routed=['exchange','selected'].includes(p.mode)
 let upper=1,lower=1
 const totals={sent:0,arrived:0,blocked:0,received:0,rejected:0,unknown:0,meet:0,separate:0,flips:0,cycles:0,stored:0}
 const poses=new Map()
 for(let t=0;t<n;t++){
  const theta=mod(p.origin+(t%p.period)*360/p.period)
  if(!poses.has(theta))poses.set(theta,gatePair(theta,p.scale,p.offset,p.reverse,p.shared))
  const g=poses.get(theta),Z=readZ(series,t,p)
  const source=routed?Z.side:1
  const touched=(side,j)=>!routed||Z.valid&&Z.side===side&&allowed(side,g.mask)&&dist(Z.angle,az(j))<=p.width+1e-9
  const due=frames[t-p.delay]?.out??null
  // Direct and rotating reference controls launch on a fixed cadence, always top to bottom.
  const j=routed?Z.j:Math.floor(t/5)%3
  const inReach=!!due&&touched(-due.side,due.dest)
  const launch=routed?touched(source,j)&&(p.mode==='exchange'||!inReach):t%5===0
  const meeting=!!(launch&&inReach&&source===-due.side&&j===due.dest)
  const parallel=!!(launch&&inReach&&!meeting)
  const flip=meeting&&p.flip!=='off'
  if(flip){
   if(source===1||p.flip==='both')upper=-upper
   if(source===-1||p.flip==='both')lower=-lower
   totals.flips++;flips.push(t)
  }
  // Pole is sampled at departure *after* the collision. Prior flights never change.
  let out=null,score=null,verdict=due?'blocked':''
  if(launch){
   const spin=p.mode==='direct'?0:p.spin*(source===1?upper:lower)
   const own=signature(series,t)
   const payload=p.payload==='shift'?shiftChannels(own):p.payload==='silent'?null:own
   out={t,side:source,j,spin,dest:mod(j+spin,3),payload}
   paths.push(out);totals.sent++
  }
  if(due){
   totals.arrived++
   if(inReach){
    const now=signature(series,t),v=compareReturns(now,due.payload,p.reader,p.delay)
    score=v.score
    verdict=!v.valid?'unknown':v.accepted?'received':'rejected'
    const altered=compareReturns(now,shiftChannels(due.payload),p.reader,p.delay)
    totals.cycles+=+altered.accepted
    totals.stored+=+altered.valid
   }
   totals[verdict]++
  }
  totals.meet+=+meeting;totals.separate+=+parallel
  const flying=totals.sent-totals.arrived
  if(flying!==totals.sent-totals.blocked-totals.received-totals.rejected-totals.unknown)throw Error('Ledger mismatch')
  const f={t,theta,g,Z,out,due,inReach,meeting,parallel,flip,upper,lower,score,verdict,flying,...totals}
  frames.push(f)
  if(out||due)events.push(f)
 }
 return {p,frames,events,flips,paths,n,last:frames.at(-1)}
}
export function ledger(s){
 const header='tick,theta,upper_open,lower_open,z,azimuth,departure,launch_spin_120,arrival,origin_tick,same_gap,other_gap,flipped,upper_pole,lower_pole,match,status,in_flight'
 return [header,...s.frames.map(f=>[f.t,f.theta,+f.g.upper.open,+f.g.lower.open,f.Z.z,f.Z.angle,
  f.out&&label(f.out.side,f.out.j),f.out?.spin,f.due&&label(-f.due.side,f.due.dest),f.due?.t,+f.meeting,+f.parallel,+f.flip,
  f.upper,f.lower,f.score,f.verdict,f.flying].join(','))].join('\n')+'\n'
}
