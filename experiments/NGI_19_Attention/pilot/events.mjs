// Extract exact integer event times from the local NGI 18 observer. No trajectory writes.
import { pathToFileURL } from "node:url"
import { resolve } from "node:path"
const [folder, source] = process.argv.slice(2)
const { read, tape, run } = await import(pathToFileURL(resolve(source, "observer.mjs")))
for (const [start, stop, stride, delays] of [
  [4100,4292,2,[15]], [6100,6228,1,[15]], [8110,8238,1,[13,15,17]]
]) {
  for (let seed=start; seed<stop; seed+=stride) {
    const a=read(folder,seed)
    const other=read(folder,seed<6100?seed+1:seed^1)
    const cue=a.omega.map(([a,b,c,d,e,f])=>+((2*((a+c+e)**2+(b+d+f)**2)/3-1)**2>=0.99))
    for (const delay of delays) {
      const t=tape(a,a,seed,{origin:30,delay,reader:'relative',mixed:false})
      function events(rule,useCue) {
        const log=[]
        const route=useCue ? {...t,frames:t.frames.map((f,i)=>({...f,match:cue[i]}))} : t
        run(route,rule,log)
        const hits=log.filter(l=>l[3]!==-1).map(l=>l[0])
        return [hits,hits.filter(i=>t.frames[i].match),log.filter(l=>l[4]).map(l=>l[0]),log.filter(l=>l[6]).map(l=>l[0])]
      }
      const side=events(3,false)
      const probes=side[0].slice(0,64).map(i=>{
        const q=a.omega[i],v=other.omega[i-delay]
        let re=0,im=0
        for(let j=0;j<6;j+=2){
          re+=q[j]*v[j]+q[j+1]*v[j+1]
          im+=q[j]*v[j+1]-q[j+1]*v[j]
        }
        return [cue[i],+(re*re+im*im>=.99)]
      })
      console.log(JSON.stringify([seed,delay,probes,side,events(2,false),events(2,true)]))
    }
  }
}
