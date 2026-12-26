import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const from=p=>readFileSync(new URL(p,import.meta.url),'utf8')
const result=new URL('../web/return-results.json',import.meta.url)
const repo=import.meta.url.split('/').at(-4)==='notebook'?'experiments/':''
const {pilot,uncued,trit,capped}=JSON.parse(from('../../../'+repo+'NGI_17_Mirror/summary.json'))
const identity={}
for(const row of from('../../047_Torus_Return/identity-results.csv').trim().split(/\r?\n/)){
 const [key,delay,period,n,own,foreign,balanced]=row.split(',')
 if(delay==='5+15+30'&&period==='all'){
   assert.equal(+n,27648)
   identity[key]={own:+own,foreign:+foreign,balanced:+balanced}
 }
}
assert.equal(Object.keys(identity).length,3)
const text=JSON.stringify({identity,pilot,uncued,trit,capped},null,2)+'\n'
if(process.argv.includes('--write'))writeFileSync(result,text)
else assert.equal(from(result).replaceAll('\r','')===text,true)
console.log('Return benchmarks matched the evidence.')
