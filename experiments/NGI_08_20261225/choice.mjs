// The three action directions are fixed at 120 degrees. Learned values
// enter only via the training table frozen on the development layouts.
export function context(m,tag,packet){
 const t=packet.telemetry
 const timing=t.centerDrift==null?'broken':t.centerDrift>3?'large':t.centerDrift>1?'small':'steady'
 const consistent=Math.sign(Math.cos(2*m))===tag
 return [timing,packet.corrected?'corrected':'plain',consistent?'match':'conflict'].join('.')
}
export function choose(policy,key,table){
 if(['trust','ask','keep'].includes(policy))return policy
 if(policy==='simple')return key==='steady.plain.match'?'trust':'ask'
 const row=table[key]
 if(!row)return 'keep'
 const [a,b]=row
 const scores=policy!=='scalar'?[a,(-a+Math.sqrt(3)*b)/2,(-a-Math.sqrt(3)*b)/2]:[a,b,0]
 if(policy==='careful')scores[0]-=.15 // require 0.10 advantage for immediate trust
 const top=Math.max(...scores)
 return scores[2]>=top-1e-9?'keep':scores[1]>=top-1e-9?'ask':'trust'
}
