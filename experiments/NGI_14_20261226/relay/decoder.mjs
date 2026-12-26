// Exact prior NGI 13 relay.mjs listener, made importable without running its writer.
import assert from 'node:assert/strict'
import {P,free,states,list} from '../../NGI_13_20261226/common.mjs'
import {target} from '../../../notebook/TriOcta_Lab/web/portal-math.js'
const {abs}=Math
// Compute proximity tracks of isolated impulses prior to evaluating the streams.
const paths=states[0].map(s=>[-1,1].map(y=>{
 const a=P.copy(s);P.transform(a,'scale',.01*y)
 return list(12,()=>{const g=P.gate(a.h);free(a,'Z');return g})
}))
const parityGap=Math.max(...[0,1].flatMap(i=>paths[i].flatMap((v,j)=>v.map((x,k)=>abs(x-paths[i+2][j][k])))))
assert(parityGap<1e-13)
// The spring sees the old sender position. Its approximately four-cycle free trace
// has only two distinguishable proximity classes. Use no impulse sign to find the class.
function listen(H,V,Z,guess,history){
 let bits=0
 for(let j=0;j<12;j++){
   const v=V[j+1]-.8*V[j]-.05*Z[j+1]+.3*(H[j]-target)
   if(abs(v+.1*(H[j]-target))<abs(v))bits|=1<<j
 }
 if(!bits)return {answer:guess,bits}
 let guess0=guess,guess1=guess
 for(let c=0;c<2;c++){
   let low=0,high=0,x=H[0],y=x,v=V[0],u=v
   const [lo,hi]=paths[c]
   for(let j=0;j<12;j++){
    const f=(bits>>j)&1
    v=.8*v+.05*Z[j+1]-(.30+.10*f*lo[j])*(x-target)
    u=.8*u+.05*Z[j+1]-(.30+.10*f*hi[j])*(y-target)
    x+=v;y+=u
    low+=(H[j+1]-x)**2+(V[j+1]-v)**2
    high+=(H[j+1]-y)**2+(V[j+1]-u)**2
   }
   history[c]+=Math.min(low,high)
   const a=low===high?guess:low<high?-1:1
   if(c===0)guess0=a;else guess1=a
 }
 return {answer:history[0]<=history[1]?guess0:guess1,bits}
}

export {listen}
