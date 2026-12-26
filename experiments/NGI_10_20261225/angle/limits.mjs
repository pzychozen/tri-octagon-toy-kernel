// Passive check on the pre-action measurements only, with no change to the run.
// For the recorded operator the last n qualifying bit updates have a common sign.
import {readFileSync,writeFileSync} from 'node:fs'
import {gunzipSync} from 'node:zlib'
import assert from 'node:assert/strict'
function impossible(x,n) {
  return n>0&&(Math.abs(x)<.05-1e-10||Math.abs(x)>2*(7/8)**n-1+1e-10)
}
const log=gunzipSync(readFileSync(new URL('events.csv.gz',import.meta.url))).toString('utf8').trimEnd().split('\n')
const columns=log.shift().split(',')
const modes={}
for(const line of log){
  const a=line.split(','),mode=a[0],v=name=>Number(a[columns.indexOf(name)])
  const h=v('h'),r=v('r'),x=v('readX'),n=v('readN')
  const slip=['halfTurn','shift5','oneFace180','oneFace5'].includes(mode)
  const flag=impossible(x,n),ask=v('refAsk')!==v('request'),route=v('route')!==v('refRoute')
  const s=modes[mode]??={visits:0,flags:0,changedAsk:0,flaggedAsk:0,changedRoute:0,flaggedRoute:0,
    histories:[],initialSlipReads:0,initialFlags:0,first:null,firstMiss:null}
  s.visits++;s.flags+=+flag;s.changedAsk+=+ask;s.flaggedAsk+=+(ask&&flag)
  s.changedRoute+=+route;s.flaggedRoute+=+(route&&flag)
  if(slip&&[64,65].includes(r)){s.initialSlipReads++;s.initialFlags+=+flag}
  if(flag&&!s.histories.includes(h))s.histories.push(h)
  if(flag)s.first??={h,r,x,n,ask,route}
  if(!flag&&(ask||route))s.firstMiss??={h,r,x,n,ask,route}
  if(mode.startsWith('two-')||mode.startsWith('learned-'))assert(!flag)
}
const target=new URL('limits.json',import.meta.url),content=JSON.stringify(modes,null,1)+'\n'
if(process.env.NGI10_MATCH)assert.equal(content,readFileSync(target,'utf8'))
else writeFileSync(target,content)
for(const [name,r] of Object.entries(modes))console.log(name,r.visits,r.flags,r.histories.length,r.initialFlags,r.flaggedAsk,r.flaggedRoute)
