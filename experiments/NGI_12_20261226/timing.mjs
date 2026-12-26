export function clock(){
 const {sin,cos,PI,hypot}=Math,tau=2*PI
 // x in radians. Clock time as a fraction of one complete turn.
 const time=(x,[u,v])=>(x+u*sin(x)+v*(1-cos(x)))/tau
 function phase(t,w){
   let a=0,b=tau
   for(let i=0;i<39;i++){
     const x=(a+b)*.5
     if(time(x,w)<t)a=x;else b=x
   }
   return (a+b)*.5
 }
 function update([u,v],batch){
   let du=0,dv=0
   for(const [x,hit] of batch){
     const z=(hit-.05)/(1+u*cos(x)+v*sin(x))
     du+=z*cos(x);dv+=z*sin(x)
   }
   u+=du/batch.length;v+=dv/batch.length
   const d=Math.max(1,hypot(u,v)/.75)
   return [u/d,v/d]
 }
 // Rotate the learned weights out of shaft coordinates for comparison only.
 function physical([u,v],mount){return [u*cos(mount)-v*sin(mount),u*sin(mount)+v*cos(mount)]}
 function duty(window,[u,v]){
   const a=window.center*PI/180
   return window.span/360+sin(window.span*PI/360)*(u*cos(a)+v*sin(a))/PI
 }
 return {time,phase,update,physical,duty}
}
