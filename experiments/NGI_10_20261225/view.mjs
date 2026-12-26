import {readFileSync,writeFileSync} from 'node:fs'
import {train} from './cases.mjs'
import {value} from './decide.mjs'
const root=process.env.TEN_OUT||'.'
function csv(path){
 const [head,...data]=readFileSync(path,'utf8').trim().split(/\r?\n/).map(v=>v.split(','))
 return data.map(row=>Object.fromEntries(head.map((k,i)=>[k,isNaN(+row[i])?row[i]:+row[i]])))
}
const data={live:csv('trial/paired.csv'),tests:csv(root+'/results.csv').map(({condition,fork,errors,paid,reads,penalty,next12,refused})=>({condition,fork,errors,paid,reads,penalty,next12,refused})),
   gain:Object.fromEntries(['high','low'].map(k=>[k,train[k].cells.map(a=>a[0]&&a[2]?value(a):null)])),online:csv(root+'/online.csv')}
const html=readFileSync('viewer.tpl','utf8').replace('/*data*/',JSON.stringify(data))
writeFileSync(root+'/Doubt.html',html)
