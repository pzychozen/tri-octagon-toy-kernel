// Two local clocks, one spring. No receiver can inspect the sender, frame start or gate.
import {readFileSync,writeFileSync,existsSync} from 'node:fs'
import assert from 'node:assert/strict'
import {read,simulate,az,dist} from '../NGI_18_Encounter/observer.mjs'
import {link,springSignal} from '../NGI_07_20261225/gate/spring.mjs'
import {encode,isOpen} from '../NGI_07_20261225/gate/pulse.mjs'
const lab=new URL('../tri-octagon-toy-kernel/notebook/TriOcta_Lab/web/',import.meta.url)
const web=existsSync(lab)?lab:new URL('../../notebook/TriOcta_Lab/web/',import.meta.url)
const {prepared}=await import(new URL('portal-gate-math.js',web))
const {portalPhysics:P}=await import(new URL('portal-math.js',web))
const {gatePair}=await import(new URL('return-gates.js',web))
const dir=process.argv[2], L=15, all=(1<<15)-1, threshold=.0003718742
const mod=x=>((x%15)+15)%15
const rng=s=>()=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return s/4294967296}
const gauss=u=>Math.sqrt(-2*Math.log(1-u()))*Math.cos(2*Math.PI*u())
const range=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const count=m=>m.toString(2).split('1').length-1
function save(name,rows){
 const keys=Object.keys(rows[0]),data=[keys,...rows.map(r=>keys.map(k=>r[k]))].map(row=>row.join(',')).join('\n')+'\n'
 const url=new URL(name+'.csv',import.meta.url)
 if(process.argv.includes('--write'))writeFileSync(url,data)
 else assert.equal(readFileSync(url,'utf8').replaceAll('\r',''),data)
}
// A contact arrives at one of the pins within reach. Keep 0 for an unknown or erased entry.
function listen(bearing,change,rule){
 const nearest=mod(Math.floor((bearing-30+1e-10)/120))%3
 const pins=[0,1,2].filter(i=>dist(az(i),bearing)<=82+1e-9).sort((a,b)=>+(b===nearest)-+(a===nearest))
 if(pins.length===1)return pins[0]+1
 if(rule==='sure')return 0
 return 1+pins[rule==='nearest'||change?0:1]
}
function inputs(seed){
 const u=rng(seed*314159+71),v=rng(seed*131071+811),w=rng(seed*31+1234)
 const oz=Math.floor(15*u()),iz=Math.floor(15*u())
 const out=[],obs=[],nearest=[],sure=[],quality=[],wrong=[],oracle=[]
 let prev=[1,1]
 const {frames}=simulate(read(dir,seed).series,{origin:30},800)
 for(const f of frames){
    const poles=[f.lower,f.upper],change=poles.some((s,i)=>s!==prev[i]);prev=poles
    const arrival=(mode,err=false)=>f.inReach?listen(f.Z.angle,change!==err,mode):0
    out.push(f.out?1+(f.out.j+f.out.spin+3)%3:0)
    obs.push(arrival('local'));sure.push(arrival('sure'));nearest.push(arrival('nearest'))
    wrong.push(arrival('local',w()<.01));quality.push(v())
    oracle.push(f.inReach?f.due.dest+1:0)
 }
 assert.deepEqual(obs,oracle)
 // Random launch and reply waits. Their realizations never reach the matcher.
 const waits=range(8,()=>Math.floor(u()*15))
 return {oz,iz,out,obs,nearest,sure,wrong,quality,waits}
}
// Each duration frame spans one 60° sweep with six samples. Sender selects only the scale.
// Exact contact masks also define the pulse shapes the receiver expects, with idle guards.
const scales=range(4,j=>encode(j*Math.PI/6,2))
const duration=scales.map(s=>range(6,i=>+isOpen(s,60*(i+.23)/6)).join(''))
assert.deepEqual(duration,['000100','001100','001110','011110'])
const checksum=v=>v.reduce((a,x,i)=>(a+(i%2?3:1)*x)%4,0)
const bits=v=>v.flatMap(x=>[x>>1,x&1])
function transmit(v,kind){
 if(kind==='duration')return [3,...v,checksum(v),0].map(i=>duration[i]).join('')
 return [1,...bits([...v,checksum(v)]),1].map(x=>x+'0').join('')
}
function unpack(str,kind){
 let a=[]
 if(kind==='duration'){
   for(let i=0;i<str.length;i+=6)a.push(duration.indexOf(str.slice(i,i+6)))
   if(a.shift()!==3||a.pop()!==0||a.includes(-1))return null
 }else{
   if(!/^10(?:[01]0)+10$/.test(str))return null
   for(let i=2;i<str.length-2;i+=4)a.push(2*Number(str[i])+Number(str[i+2]))
 }
 const test=a.pop()
 return test===checksum(a)?a:null
}
// Start on measured spring activity only. A fixed waveform has a known first-on offset.
function reader(k,kind){
 const n=transmit(Array(k).fill(0),kind).length
 let buffer=''
 return function(on){
   if(!buffer&&!on)return
   if(!buffer&&kind==='duration')buffer='0'
   buffer+=on?'1':'0'
   if(buffer.length<n)return
   const data=unpack(buffer,kind);buffer=''
   return {data,n}
 }
}
// Oldest-to-newest due memory, ending at the latest possible snapshot tick.
// The forecast interval must be common to every observation in a report.
function consistent(history,slot,bank,mask){
 let answer=0
 for(let shift=0;shift<15;shift++)if(mask&(1<<shift)){
   for(let back=0;back<=14;back++){
     let ok=true
     for(let j=0;j<15&&ok;j++){
       const x=bank[mod(slot-back-j-shift)]
       if(x&&x!==history[28-back-j])ok=false
     }
     if(ok){answer|=1<<shift;break}
   }
 }
 return answer
}
const len=(n,k)=>transmit(Array(n).fill(0),k).length
const pulse=range(12,t=>gatePair(30+30*t,.84,30,true,false).mask)
assert.deepEqual(pulse,[1,2,1,2,1,2,1,2,1,2,1,2])
function trial(input,seed,states,kind,arm='normal',loss=0,record=false){
 const {oz,iz,out,waits,quality}=input
 const observations=input[arm==='wrong'||arm==='nearest'||arm==='sure'?arm:'obs']
 const sigma=arm==='noise'?1e-4:arm==='loud'?3e-4:1e-9
 const u=rng(seed*31+18),I=P.copy(states[0]),O=P.copy(states[1])
 const result={seed,kind,arm,loss,sent:0,decoded:0,replies:0,valid:0,bad:0,contentBits:0,sweeps:0,on:0,samples:0,wrongBits:0,first:-1,ack:-1,answer:-1,truth:mod(oz-iz),state:'wait',left:15,heard:0}
 const inner=reader(2,kind),outer=reader(15,kind)
 const aLen=len(15,kind),bLen=len(2,kind),period=180
 const lastTick=29+3*period+28+aLen+bLen
 const bank=Array(15).fill(0),pipe=Array(15).fill(0),history=Array(28+aLen+1).fill(0)
 let mask=all,request=null,reply=null,replyNo=0
 // A request waits a bounded number of ticks before starting. A listener sees no start event.
 function packet(t,payload,index,direction){
    let delay=waits[index%8]
    if(kind==='slots'){
       // First sample must land on the selected end. Still within 0..14.
       if(((t+delay+1)&1)!==direction)delay=delay===14?13:delay+1
    }
    const word=transmit(payload,kind)
    result.contentBits+=2*payload.length
    result.sweeps+=word.length/(kind==='duration'?6:2)
    return {start:t+1+delay,word}
 }
 const active=(pkt,t)=>pkt&&t>=pkt.start&&t<pkt.start+pkt.word.length
 for(let t=0;t<=lastTick;t++){
   const visible=quality[t]>=loss/100?observations[t]:0
   bank[mod(t+iz)]=visible
   result.heard+=+!!visible
   history.push(pipe.shift());history.shift();pipe.push(out[t])
   if(t>=29&&(t-29)%period===0&&result.sent<4){
      request=packet(t,bank,result.sent*2,0);result.sent++
   }
   const up=active(request,t),down=active(reply,t)
   if(up&&down){result.bad++;break}
   const sending=up?request:down?reply:null
   const bit=sending&&sending.word[t-sending.start]==='1'
   if(kind==='slots'&&bit)assert.equal(pulse[t%12],up?1:2)
   const on=!!bit&&arm!=='blocked'
   const A=down?O:I,B=down?I:O
   const hi=I.h,vi=I.v,ho=O.h,vo=O.v
   link(A,B,on,'spring')
   result.on+=+on
   const observe=(h,v,s)=>Math.abs(springSignal(h+sigma*gauss(u),v+sigma*gauss(u),s.v+sigma*gauss(u),s.z))>threshold
   const sigI=observe(hi,vi,I),sigO=observe(ho,vo,O)
   result.samples+=2
   result.wrongBits+=+(sigO!==!!(up&&on)) + +(sigI!==!!(down&&on))
   const report=outer(sigO),correction=inner(sigI)
   if(record)timeline.push({t,kind,innerSlot:mod(t+iz),outerSlot:mod(t+oz),fromInner:+!!(up&&on),fromOuter:+!!(down&&on),readAtOuter:+sigO,readAtInner:+sigI,contact:visible,foreseen:history.at(-1),candidates:count(mask)})
   if(report){
     if(report.data){
       result.decoded++
       const latest=t-report.n
       const prior=history.slice(0,29)
       mask=consistent(prior,mod(latest+oz),report.data,mask)
       const residue=count(mask)===1?Math.log2(mask):15
       if(result.first<0&&residue!==15)result.first=t
       result.left=count(mask)
       if(!active(reply,t)&&result.replies<4){
          reply=packet(t,[residue>>2,residue&3],1+replyNo*2,1);replyNo++;result.replies++
       }
     }else result.bad++
   }
   if(correction){
     if(correction.data){
       result.valid++
       const x=4*correction.data[0]+correction.data[1]
       if(x!==15){result.answer=x;result.ack=t;result.state=x===result.truth?'hit':'wrong';break}
     }else result.bad++
   }
 }
 if(arm==='normal'&&result.wrongBits===0){
    assert(mask&(1<<result.truth));assert.notEqual(result.state,'wrong')
    assert.equal(result.decoded,result.sent);assert.equal(result.valid,result.sent)
 }
 return result
}
const rows=[],timeline=[]
for(const start of [15100,25100])for(let seed=start;seed<start+128;seed++){
  const data=inputs(seed),u=rng(seed*39197+903)
  const states=[prepared('A',u()*6,Math.floor(u()*12),'Z'),prepared('B',u()*6,Math.floor(u()*12),'Z')]
  for(const kind of ['duration','slots']){
    for(const loss of [0,25,50])rows.push(trial(data,seed,states,kind,'normal',loss,seed===25100&&!loss))
    if(start===25100)for(const mode of ['blocked','nearest','sure','wrong','noise','loud'])rows.push(trial(data,seed,states,kind,mode))
  }
}
save('wire',rows);save('timeline',timeline)
const stats=[]
for(const start of [15100,25100])for(const kind of ['duration','slots'])for(const arm of ['normal','blocked','nearest','sure','wrong','noise','loud'])for(const loss of arm==='normal'?[0,25,50]:[0]){
 const group=rows.filter(r=>r.seed>=start&&r.seed<start+128&&r.kind===kind&&r.arm===arm&&r.loss===loss)
 if(!group.length)continue
 const sum=k=>group.reduce((s,r)=>s+r[k],0),times=group.filter(r=>r.state==='hit').map(r=>r.ack).sort((a,b)=>a-b)
 const n=times.length,wrong=group.filter(r=>r.state==='wrong').length
 stats.push({start,kind,arm,loss,hit:n,wrong,wait:128-n-wrong,med:n?(times[n>>1]+times[(n-1)>>1])/2:'',reports:sum('sent'),decoded:sum('decoded'),replies:sum('replies'),valid:sum('valid'),contentBits:sum('contentBits'),on:sum('on'),samples:sum('samples'),wrongBits:sum('wrongBits'),bad:sum('bad')})
}
save('summary',stats)
console.log(scales,duration);console.table(stats.filter(r=>r.start===25100))
