import {Worker,isMainThread,workerData} from 'node:worker_threads'
import {study,methods} from './study.mjs'
const directory=process.env.NGI_RESULTS||'results'
if(!isMainThread){
  for(const [bank,method] of workerData)study(bank,method,directory)
}else{
  function run(tasks){
    return new Promise((resolve,reject)=>{
      const w=new Worker(new URL(import.meta.url),{workerData:tasks})
      w.on('error',reject)
      w.on('exit',c=>c?reject(Error(String(c))):resolve())
    })
  }
  const count=Number(process.env.NGI_WORKERS||10)
  const banks=['original','fresh']
  const list=Object.keys(methods).filter(x=>x!=='edges')
  // A permuted signal tape is a deliberately mismatched negative control.
  // Each bank's source tape must be written before the control starts.
  const tasks=banks.flatMap(b=>['edges',...list.filter(x=>x!=='shuffle')].map(m=>[b,m]))
  const jobs=Array.from({length:count},()=>[])
  tasks.forEach((t,i)=>jobs[i%count].push(t))
  for(const job of jobs)for(const [b,m] of job.slice())if(m==='edges')job.push([b,'shuffle'])
  await Promise.all(jobs.filter(j=>j.length).map(run))
}
