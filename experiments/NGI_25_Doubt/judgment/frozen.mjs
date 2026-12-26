// NGI 25. Read-only adapter, one controller per episode.
// Call on every local parity tick, even if the opening is unavailable.
import {readFileSync} from 'node:fs'
import {create,cell,update,value} from '../../NGI_10_20261225/decide.mjs'
const fit={plain:[],strength:[],doubt:[]}
for(const line of readFileSync(new URL('./fit.csv',import.meta.url),'utf8').trim().split(/\r?\n/).slice(1)){
  const [name,key,n,y,m,z]=line.split(',')
  if(Math.min(+n,+m)>=24)fit[name][+key]=+(value([+n,+y,+m,+z])>.03)
}
export function frozen(D,method='doubt'){
  if(!Number.isInteger(D)||D<1||D>24||!Object.hasOwn(fit,method))throw Error('Invalid frozen policy or delay')
  const history=new Uint8Array(D),mind=create('study','free',.03,null)
  let last=-1e6,evidence=-1e6,due=-1,offer=0,prev=-1
  return function tick(t,eligible,heard){
    if(prev<0?(t!==0&&t!==1):t!==prev+2)throw Error('Expected each local parity tick')
    prev=t
    const i=(t>>1)%D
    const clue=+(heard&&!history[i])
    history[i]=+eligible
    if(heard)last=t
    if(clue)evidence=t
    if(t===due)update(mind,{freeze:false},heard?1:-1)
    if(!eligible)return {send:0,retry:0,clue}
    if(t-last<=24)return {send:1,retry:0,clue}
    if(t<offer)return {send:0,retry:0,clue}
    due=t+2*D
    offer=t+48
    const bin=cell(mind.x,mind.n),k=t%12+12*(t-evidence<=480)
    const plain=fit.plain[k]??0
    const strength=fit.strength[k+24*(bin%5)]??plain
    const doubt=fit.doubt[k+24*bin]??strength
    const send=method==='plain'?plain:method==='strength'?strength:doubt
    return {send,retry:send,clue}
  }
}
