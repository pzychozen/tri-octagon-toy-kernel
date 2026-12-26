// Rebuild held-out decisions via repeated exact prefix replays. Running the
// pilot for a whole transcript with later actions zeroed cannot affect any
// current arrival until the newly chosen flight and reply have both arrived.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {gunzipSync} from 'node:zlib'
import {pair,scene,episode,full,N} from '../pilot/decide.mjs'
import {frozen} from './frozen.mjs'
const [keys,...lines]=gunzipSync(readFileSync(new URL('./test.csv.gz',import.meta.url))).toString().trim().split(/\r?\n/)
const names=keys.split(','),pool=new Map()
for(const s of lines){
  const a=s.split(','),r=Object.fromEntries(names.map((name,i)=>[name,a[i]]))
  if(!['doubt','strength','plain'].includes(r.method))continue
  const k=[r.method,r.calendar,r.D,r.b,r.reply].join('/')
  if(!pool.has(k)||+r.knocks>+pool.get(k).knocks)pool.set(k,r)
}
const folder=process.argv[2],cache=new Map()
let retries=0,contacts=0
for(const r of pool.values()){
  const seed=+r.seed,D=+r.D,b=+r.b,mode=+r.mode
  if(!cache.has(seed))cache.set(seed,pair(seed,folder))
  const e={...scene(cache.get(seed),seed,D,b,r.calendar),replyOnly:!!+r.reply}
  const donor=episode(e,2,full),actor=frozen(D,r.method),plan=new Int8Array(N)
  let retry=0
  const replay=()=>episode(e,mode,{kind:'plan'},donor,plan)
  for(let at=b;at<N;at+=2*D){
    const {heard}=replay()
    for(let t=at;t<Math.min(N,at+2*D);t+=2){
      const choice=actor(t,e.L.pin[t]>=0,heard[t]>=0)
      plan[t]=choice.send;retry+=choice.retry
    }
  }
  const {log}=replay()
  for(const key of ['launch','traffic','effects'])assert.equal(log[key],+r[key])
  assert.equal(retry,+r.knocks)
  retries+=retry;contacts+=log.traffic
}
assert.equal(pool.size,72)
console.log('Verified adapter on',pool.size,'transcripts with',retries,'retries and',contacts,'contacts')
