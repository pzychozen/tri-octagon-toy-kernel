// 047 Exchange. Withhold both the incoming letter and the two pole sensors.
// A second control restores the change sensor but drops entire contact events.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {read,simulate,az,dist} from '../../NGI_18_Encounter/observer.mjs'
const L=15,letters=[0,1,2],mod=x=>(x+3)%3
const nearest=a=>mod(Math.floor((a-30+1e-10)/120))
const single=a=>a.size===1?[...a][0]:null
const choices=a=>letters.filter(i=>dist(a,az(i))<=82+1e-9)
function sensor(frames){
 let prev=[1,1]
 return frames.map(f=>{
    const current=[f.lower,f.upper],idx=+(f.Z.side===1),flip=prev[idx]!==current[idx]
    prev=current
    return f.inReach?{end:f.Z.side,a:f.Z.angle,flip}:null
 })
}
// At t, advance delayed sign sets through k=t-15. The letter that arrived at
// k depends only on earlier launches. A witnessed hit at k fixes the nearest
// outgoing pin. If no hit at k, a launch could have used any pin but no flip.
function raw(stream,known){
 const poles={1:known?[1]:[-1,1],'-1':known?[1]:[-1,1]},turns=[]
 return stream.map((now,t)=>{
    const k=t-L,past=stream[k],side=past?.end??(now?-now.end:0)
    if(!side)return null
    const before=poles[side],signs=new Set(),dest=new Set(),sources=new Set()
    for(const p of before)for(const change of turns[k]||[1]){
       const q=p*change
       if(!now){signs.add(q);continue}
       for(const d of choices(now.a)){
          const j=mod(d+q)
          if(past&&nearest(past.a)!==j)continue
          signs.add(q);dest.add(d);sources.add(j)
       }
    }
    assert(signs.size);poles[side]=[...signs]
    if(!now)return null
    turns[t]=[...new Set([...dest].map(d=>d===nearest(now.a)?-1:1))]
    return {j:single(sources),d:single(dest),link:!!past}
 })
}
// No absolute sign readings here. Every time two observed contacts are
// exactly one flight apart, the launch pin at k fixes its post-contact sign.
function anchor(stream){
 const signs={1:1,'-1':1},acquired={1:false,'-1':false}
 return stream.map((now,t)=>{
    const past=stream[t-L]
    if(past?.flip)signs[past.end]*=-1
    if(!now)return null
    const side=-now.end,c=choices(now.a),near=nearest(now.a)
    const d=c.length===1||now.flip?near:c.find(x=>x!==near)
    let reset=false
    if(past){
       const delta=mod(nearest(past.a)-d)
       assert(delta===1||delta===2)
       const inferred=delta===1?1:-1
       reset=signs[side]!==inferred
       signs[side]=inferred;acquired[side]=true
    }
    return {j:mod(d+signs[side]),reset,calibrated:acquired[side],link:!!past}
 })
}
const rows=[]
for(const start of [15100,25100])for(let seed=start;seed<start+128;seed++){
 const {frames}=simulate(read(process.argv[2],seed).series,{origin:30})
 const recorded=sensor(frames),only=recorded.map(r=>r&&{a:r.a,end:r.end})
 for(const known of [true,false]){
    const results=raw(only,known)
    let seen=0,exits=0,arrivals=0,linked=0
    for(const [t,r] of results.entries())if(r){
       const f=frames[t].due;seen++;linked+=+r.link
       if(r.j!==null){assert.equal(r.j,f.j);exits++}
       if(r.d!==null){assert.equal(r.d,f.dest);arrivals++}
    }
    rows.push({seed,arm:known?'raw':'hidden',seen,linked,exits,wrong:0,wait:seen-exits,arrivals,resets:0})
 }
 let x=(seed+217081)>>>0
 const u=recorded.map(()=>((x=(Math.imul(1664525,x)+1013904223)>>>0)/4294967296))
 for(const rate of [0,.1,.25,.5]){
   const results=anchor(recorded.map((v,i)=>u[i]<rate?null:v))
   let seen=0,linked=0,wrong=0,resets=0
   for(const [t,r] of results.entries())if(r){
      seen++;linked+=+r.link;resets+=+r.reset
      wrong+=+(r.j!==frames[t].due.j)
      if(r.link||rate===0)assert.equal(r.j,frames[t].due.j)
   }
   rows.push({seed,arm:'anchor'+Math.round(rate*100),seen,linked,exits:seen-wrong,wrong,wait:0,arrivals:seen,resets})
 }
}
// Identical complete streams of arrival angles, different launch and arrival pins.
function witness(start){
 const t=Array.from({length:46},(_,i)=>i),series={t}
 for(let j=0;j<3;j++)for(const field of ['mag','arg','Z_vec'])series[field+j]=t.map(()=>+(field==='mag'))
 for(const [i,end,bearing] of [[0,-1,start],[15,1,46]]){
    series.Z_vec0[i]=Math.cos(bearing*Math.PI/180);series.Z_vec1[i]=Math.sin(bearing*Math.PI/180);series.Z_vec2[i]=end
 }
 const {frames}=simulate(series,{origin:30})
 const views=sensor(frames).map(x=>x&&[x.end,x.a])
 return {views,source:frames[15].due.j,arrival:frames[15].due.dest}
}
const a=witness(210),b=witness(90)
assert.deepEqual(a.views,b.views)
assert.equal(a.views.filter(Boolean).length,1)
assert.deepEqual([a.source,a.arrival,b.source,b.arrival],[1,0,0,2])
const keys=Object.keys(rows[0])
for(const arm of new Set(rows.map(x=>x.arm))){
 const r=rows.filter(x=>x.arm===arm)
 console.log(arm,Object.fromEntries(keys.slice(2).map(k=>[k,r.reduce((s,x)=>s+x[k],0)])))
}
const path=new URL('bearing.csv',import.meta.url)
const csv=[keys,...rows.map(x=>keys.map(k=>x[k]))].map(row=>row.join(',')).join('\n')+'\n'
if(process.argv.includes('--write'))writeFileSync(path,csv)
else assert.equal(readFileSync(path,'utf8').replaceAll('\r',''),csv)
