import {audit} from './guard.mjs'
// Require a calibrated standard odd map and the exact policy that wrote it.
// Enumerating alternatives uses no stored bin. A bin is compatible if
// BOTH the phase and length-ratio tests pass for that same root.
export function envelope(mNow,T,options={mode:'center'}){
 const roots=[]
 for(let j=1;j<255;j++){
 const a=audit(mNow,T,{j,tag:1},options)
 for(const x of a.roots){
   let r=roots.find(r=>Math.abs(x.delta-r.delta)<1e-8)
   if(!r){r={bearing:x.bearing,delta:x.delta,tag:x.tag,low:j,high:j,count:0};roots.push(r)}
   r.high=j;r.count++
 }
 }
 return roots
}
