// Diagnostic extracted from NGI_22_Recovery/rewind.mjs, without the CLI.
import {near} from '../../NGI_22_Recovery/lower.mjs'
const k=[1,1.2208964704604097,6.35310346037241],g=.6625,eps=.003,a=1-3*g
const phase=t=>(t%12)*Math.PI/6,macro=t=>.618*Math.cos(3*(phase(t)-.244))*Math.exp(-.577*.02*t)
const norm=w=>Math.hypot(...w)
function areas(w){
 const z=(i,j)=>.5*(w[i]*w[j+1]-w[i+1]*w[j])
 return [z(2,4),z(4,0),z(0,2)]
}
// The horizontal bearing and the current normalized signed areas give
// a scalar equation if the macro and chiral rays are sufficiently distinct.
function magnitude(w,angle,t){
 const [x,y]=areas(w),theta=phase(t),r=angle*Math.PI/180
 const top=macro(t)*Math.sin(theta-r),bottom=x*Math.sin(r)-y*Math.cos(r)
 if(Math.abs(bottom)<1e-9||Math.abs(top)<1e-9)return null
 const u=top/bottom
 if(!(u>0))return null
 return 2*u/(1+Math.sqrt(1+4*u))
}
function reconstruct(w,angle,t,mode,measured){
 const r=mode==='full'?measured:mode==='unit'?1:magnitude(w,angle,t)
 if(!r||r>4)return null
 let y=w.map(x=>x*r)
 const b=Array(6),x=Array(6)
 for(let step=0;step<15;step++){
    for(let i=0;i<6;i++)x[i]=y[i]
    let err
    for(let it=0;it<24;it++){
       for(let i=0;i<6;i+=2){
          const alpha=eps*(k[i/2]-x[i]*x[i]-x[i+1]*x[i+1])
          b[i]=y[i]-x[i]*alpha;b[i+1]=y[i+1]-x[i+1]*alpha
       }
       const sumR=g*(b[0]+b[2]+b[4]),sumI=g*(b[1]+b[3]+b[5])
       err=0
       for(let i=0;i<6;i++){
          const z=(b[i]-(i%2?sumI:sumR))/a
          err=Math.max(err,Math.abs(x[i]-z));x[i]=z
       }
       if(err<2e-14)break
    }
    if(!(err<1e-12)||norm(x)>4)return null
    for(let i=0;i<6;i++)y[i]=x[i]
 }
 const p=t-15,q=norm(y),m=macro(p)*q/(1+q),v=areas(y)
 const X=v[0]+m*Math.cos(phase(p)),Y=v[1]+m*Math.sin(phase(p))
 if(v[2]+m<=1e-9||Math.hypot(X,Y)<=1e-9)return null
 const degree=(Math.atan2(Y,X)*180/Math.PI+360)%360
 if(Math.abs((degree+90)%120)<1e-6||Math.abs((degree+90)%120-120)<1e-6)return null
 return near(degree)
}
export {reconstruct}
