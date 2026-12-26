// Transfer a timing preference to a changing clearance. Probe the 666-site rule directly.
import {G,rng,csv,mean,se} from './common.mjs'
import {clock} from './timing.mjs'
import assert from 'node:assert/strict'
const {update,physical,duty}=clock()
const {V,sites,rad,dot,sub,mod}=G
const {cos,sin,PI}=Math
const zero=[0,0],O=[3,10,0],baseline=.885
function open(P,i,j){
 const a=P[i],b=P[j]
 for(let k=0;k<37;k++)if(k!==i&&k!==j&&dot(sub(P[k],a),sub(P[k],b))<=1e-11)return false
 return true
}
const ratio=(t,[u,v,shift=0])=>baseline+shift+.105*(u*cos(t*rad)+v*sin(t*rad))/.75
// Obtain angular extent by bisection within broad sector brackets. Check independently on a grid.
function span(i,w){
 const base=120*((1+O.indexOf(i))%3)
 const valid=x=>open(sites(base+x,ratio(base+x,w)),i,19)
 function root(a,b){
   const s=valid(a);assert(s!==valid(b))
   for(let j=0;j<36;j++){
    const c=(a+b)/2
    if(valid(c)===s)a=c;else b=c
   }
   return (a+b)/2
 }
 const left=root(-90,-45),right=root(-45,0)
 return {span:right-left,center:base+(left+right)/2}
}
const trials=[]
for(let h=0;h<512;h++){
 const u=rng(3717919+8191*h),m=2*PI*u()
 let w=zero
 for(let t=0;t<24;t++){
   const batch=[]
   for(let n=0;n<24;n++){
     let x
     do{x=2*PI*u()}while(1.75*u()>1+w[0]*cos(x)+w[1]*sin(x))
     const yes=open(sites((x+m)/rad,baseline),3,19)
     batch.push([x,+(u()<(yes?.95:.05))])
   }
   w=update(w,batch)
 }
 const p=physical(w,m),rev=p.map(x=>-x)
 const factor=1/(1+Math.hypot(...p)/2),shift=-.07*factor*dot([...p,0],[...p,0])
 const matched=[factor*p[0],factor*p[1],shift]
 for(const [arm,resize,timing] of [['static',zero,zero],['time',zero,p],['size',p,zero],['reverseSize',rev,zero],['both',p,p],['matched',matched,p]]){
   const windows=O.map(i=>span(i,resize)),holds=windows.map(win=>duty(win,timing))
   const widthDelta=((resize[2]||0)+.07*(resize[0]*timing[0]+resize[1]*timing[1]))/baseline
   if(arm!=='both')assert(Math.abs(widthDelta)<1e-12)
   const row={arm,h,u:resize[0],v:resize[1],a:timing[0],b:timing[1],width:windows[0].span,share:holds[0],second:holds[1],third:holds[2],widthDelta}
   {
    let s=0
    for(let i=0;i<(h<12?3600:120);i++){
      const t=(h<12?.1:3)*i+.037,c=ratio(t,resize),P=sites(t,c)
      assert(c>=.78-1e-10&&c<=.99+1e-10)
      for(let j=0;j<3;j++)assert.equal(open(P,O[j],19),Math.abs(mod(t-windows[j].center+180)-180)<windows[j].span/2)
      assert(!open(P,1,21))
      s+=G.width(t,c)*(1+timing[0]*cos(t*rad)+timing[1]*sin(t*rad))-G.width(t,baseline)*(1+widthDelta)
    }
    assert(Math.abs(s)<1e-9)
   }
   trials.push(row)
 }
}
csv('resize',trials)
const summary=['static','time','size','reverseSize','both','matched'].map(arm=>{
 const a=trials.filter(r=>r.arm===arm),v=k=>a.map(r=>r[k])
 return {arm,N:a.length,width:mean(v('width')),share:mean(v('share')),se:se(v('share')),wins:a.filter(r=>r.share>trials[0].share+1e-10).length,second:mean(v('second')),third:mean(v('third')),widthDelta:mean(v('widthDelta'))}
})
csv('resize_summary',summary);console.table(summary)
