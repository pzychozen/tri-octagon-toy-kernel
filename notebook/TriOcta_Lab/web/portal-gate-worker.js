import {preparePair,samples,classify} from './portal-gate-math.js'
let last,prepared,batch,fingerprint
self.onmessage=({data:{p,plan,starts,which,noise,seed,id}})=>{
  try{
    const key=JSON.stringify([p.a,p.b,p.ac,p.bc])
    if(last!==key){
      prepared=starts.map((row,i)=>{
        if(i%48===0)self.postMessage({id,progress:Math.round(70*i/starts.length)})
        return preparePair(p,row)
      })
      batch=null;last=key
    }
    const config=JSON.stringify([key,p.message,p.beta,p.route,plan.steps.map(r=>r.enabled)])
    if(!batch||config!==fingerprint){
      batch=prepared.map((pair,i)=>{
        if(i%64===0)self.postMessage({id,progress:70+Math.round(28*i/768)})
        return {clock:(pair[1].counter+plan.n)%4,samples:[-1,1].map(j=>samples(pair,p,plan,j))}
      })
      fingerprint=config
    }
    self.postMessage({id,result:classify(batch,which,noise,seed)})
  }catch(error){self.postMessage({id,error:error.message})}
}
