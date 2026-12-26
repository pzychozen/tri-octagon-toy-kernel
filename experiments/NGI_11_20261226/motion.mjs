// This module sees only the frozen default, paid suggestion and chosen
// outcome. No inspector identifiers, quality sequence, target or street data.
export function cycle(){
 let H=0,Z=0,n=0
 return {
   take(defaultRoad,checkedRoad,y){
     const h=defaultRoad*checkedRoad
     H+=h; Z+=h*(2*y-1); n++
   },
   read(){
     // atan(H/Z) folds by pi, so a negative default advantage works too.
     // Do not assign an angle to a small denominator.
     return Math.abs(Z)>=n*.25&&n?Math.atan(H/Z):null
   }
 }
}
function differences(v){
 return v.map((y,i)=>i===0||y===null||v[i-1]===null?null:y-v[i-1]).slice(1)
}
function paired(a,b,lag){
 let ab=0,aa=0,bb=0,n=0
 for(let i=0;i<a.length;i++){
   const x=a[i],y=b[(i+lag)%a.length]
   if(x===null||y===null)continue
   ab+=x*y;aa+=x*x;bb+=y*y;n++
 }
 if(n<16||!aa||!bb)return null
 return ab/Math.sqrt(aa*bb)
}
export function detect(a,b){
 const da=differences(a),db=differences(b)
 const shifts=da.map((_,lag)=>paired(da,db,lag))
 const score=shifts[0]
 const qualified=a.filter(Number.isFinite).length>=24&&b.filter(Number.isFinite).length>=24&&shifts.every(Number.isFinite)
 const loud=qualified&&score>.45
 const rank=qualified?1+shifts.slice(1).filter(s=>s>=score).length:null
 return {score,rank,qualified,loud,share:loud&&rank===1}
}
// In this experiment B has already invited a check. No new B outcome is available.
export function buy(link,currentA){
 return !link||currentA===null||currentA>=Math.PI/6
}
