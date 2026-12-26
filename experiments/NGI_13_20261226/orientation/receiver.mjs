// Receiver for two successive bursts. The only runtime inputs are six spring counts
// and 360 tick decisions obtained from B's own spring residual.
// Fixed geometry, frame lengths and the chosen cube-to-shell register are public.
import {orders,read,rules,bound,wrap} from '../../NGI_09_20261225/six/six.mjs'
import {G} from '../../NGI_12_20261226/common.mjs'
import {clock} from '../../NGI_12_20261226/timing.mjs'
const {PI,cos,sin,asin,hypot,atan2,abs}=Math, turn=2*PI,deg=PI/180
export const count=360,ids=[3,10,0]
export const mod=(x,n=1)=>(x%n+n)%n
export const startAngle=({start,direction})=>mod(start+(direction<0?1:0),6)*60*deg
export const T=clock().time
export const rot=([u,v],a)=>[u*cos(a)-v*sin(a),u*sin(a)+v*cos(a)]
export const dist=([x,y],[u,v])=>hypot(x-u,y-v)
export const angle=([x,y])=>atan2(y,x)
export function valid(t,outer){
  const P=G.sites(t/deg,.885),a=P[outer],b=P[19]
  return P.every((x,i)=>i===outer||i===19||G.dot(G.sub(x,a),G.sub(x,b))>1e-11)
}
// One positive interval per partner in this geometry. Solve at calibration only.
export const windows=ids.map((id,i)=>{
  function endpoint(d){
    let lo=(75+120*i)*deg,hi=lo+d*80*deg
    if(!valid(lo,id)||valid(hi,id))throw Error('interval')
    for(let j=0;j<48;j++){
      const mid=(lo+hi)/2
      if(valid(mid,id))lo=mid;else hi=mid
    }
    return (lo+hi)/2
  }
  const a=endpoint(-1),b=endpoint(1)
  return {a,b,mid:(a+b)/2}
})
const W=windows[0].b-windows[0].a
const factor=turn/(3*sin(W/2)),vectorBound=2*factor/count
export const endpointBound=.5+2*vectorBound*count/turn
export const tolerance=vectorBound+1e-10
export function pattern(w,alpha,d){
 return windows.map(({a,b},i)=>{
   const entry=d>0?a:b,exit=d>0?b:a
   return {i,entry,exit,order:mod(d*(entry-alpha),turn),rise:mod(d*(T(entry,w)-T(alpha,w))),length:T(b,w)-T(a,w)}
 }).sort((a,b)=>a.order-b.order)
}
export function segment(bits){
 const rows=[]
 for(let i=0;i<count;i++)if(bits[i]&&!bits[mod(i-1,count)]){
   let n=1
   while(n<count&&bits[mod(i+n,count)])n++
   rows.push({rise:i,n})
 }
 return rows
}
export function fit(rows,order){
 const d=order.direction,alpha=startAngle(order)
 if(rows.length!==3)return {reason:'count'}
 const assigned=pattern([0,0],alpha,d)
 const ticks=[0,0,0]
 for(let j=0;j<3;j++)ticks[assigned[j].i]=rows[j].n
 const raw=[cos,sin].map(f=>factor*windows.reduce((a,w,i)=>a+f(w.mid)*ticks[i],0)/count)
 const r=hypot(...raw),w=raw.map(x=>x/Math.max(1,r/.75))
 const fits=pattern(w,alpha,d)
 const edge=(x,y)=>abs(mod(x-y+.5)-.5)*count
 const residual=Math.max(...rows.flatMap(({rise,n},j)=>[
   edge(rise/count,fits[j].rise),
   edge((rise+n)/count,fits[j].rise+fits[j].length)
 ]))
 const gap=abs(ticks.reduce((s,v)=>s+v,0)-3*count*W/turn)
 const reason=r>.75+tolerance?'range':gap>3?'total':residual>4?'edges':'ok'
 return {w,r,residual,gap,ticks,reason}
}
export function decode(header,bits,kind='half',mark=false){
 const o=read(header,rules[kind])
 if(o.reason!=='unique')return {reason:'header-'+o.reason,o}
 const g=fit(segment(bits),o)
 if(mark&&g.reason==='ok'){
   const r=hypot(...g.w)
   if(r<.10||abs(wrap(angle(g.w)-o.w))>bound+asin(tolerance/r))g.reason='marker'
 }
 return {o,...g}
}
export function hypotheses(bits){
 const rows=segment(bits)
 return orders.filter(o=>fit(rows,o).reason==='ok')
}
