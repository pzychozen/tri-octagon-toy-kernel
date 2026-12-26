// A return carries normalized, labelled Omega. No clock, run id or launch history.
// One column per channel, in real/imaginary pairs. Store this once at departure.
export function signature(series,i){
 if(!Number.isSafeInteger(i)||i<0)return null
 const m=[0,1,2].map(k=>series?.['mag'+k]?.[i])
 const a=[0,1,2].map(k=>series?.['arg'+k]?.[i])
 if(!m.every(t=>Number.isFinite(t)&&t>=0)||!a.every(Number.isFinite))return null
 const scale=Math.max(...m)
 if(!scale)return null
 const w=m.map(v=>v/scale),d=Math.hypot(...w)
 return w.flatMap((x,j)=>[x/d*Math.cos(a[j]),x/d*Math.sin(a[j])])
}

function good(x){
 return Array.isArray(x)&&x.length===6&&x.every(Number.isFinite)&&Math.abs(Math.hypot(...x)-1)<1e-8
}
export function shiftChannels(payload,steps=1){
 if(!good(payload)||!Number.isInteger(steps))return null
 const j=2*((steps%3+3)%3)
 return payload.slice(j).concat(payload.slice(0,j))
}

export const cutoffs=Object.freeze({relative:.99,bearing:.3,parity:.995})
export function compareReturns(now,payload,mode='relative',delay=null){
 const threshold=cutoffs[mode]
 if(!Number.isFinite(threshold))throw new RangeError('Unknown return comparison')
 if(!good(now)||!good(payload)||(mode==='parity'&&(!Number.isSafeInteger(delay)||delay<0)))return {valid:false,score:null,threshold,accepted:false}
 // Optional known transit time. Apply the isolated g = 2/3 graph half-turn
 // on odd delays. This is an approximation for the nonlinear recorded run.
 if(mode==='parity'&&delay%2){
  const center=[0,1].map(j=>2*(payload[j]+payload[j+2]+payload[j+4])/3)
  payload=payload.map((v,i)=>center[i%2]-v)
 }
 let re=0,im=0
 for(let j=0;j<6;j+=2){
  re+=now[j]*payload[j]+now[j+1]*payload[j+1]
  im+=now[j]*payload[j+1]-now[j+1]*payload[j]
 }
 const score=Math.min(1,mode!=='bearing'?re*re+im*im:Math.max(0,re)**2)
 return {valid:true,score,threshold,accepted:score>=threshold}
}
