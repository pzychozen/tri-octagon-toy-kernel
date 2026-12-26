// Logical assignment of A/B/C to *existing* counter differences, distinct
// from the immutable 047 gap axes and from the unmodified native state.
import assert from 'node:assert/strict'
import {counter,prepare,read,audit,rollback,faces} from '../../NGI_15_20261226/guard/prepare.mjs'
import {turn,wait} from '../../NGI_14_20261226/relay/receiver.mjs'
import {az} from '../../NGI_18_Encounter/observer.mjs'
import {readFileSync,writeFileSync} from 'node:fs'
const ids=[[0],[5],[2,3,6]],pins=[0,1,2]
const all=[0,1,2,3,4,5,6],outer=[2,3,6],tau=2*Math.PI
const sets=(f,i)=>counter(f,ids[i][0],1)
export function inspect(f){
 let word=0
 for(const i of pins){
  const d=sets(f,i)
  if(d===2)return -1
  word|=+(d===0)<<i
 }
 return word
}
export function assign(f,word){
 let touches=0
 for(const i of pins){
  const desired=1-(word>>i&1)
  const d=4*((desired-sets(f,i)+3)%3)
  if(d)for(const j of ids[i]){
   f[j].counter=(f[j].counter+d)%12
   touches++
  }
 }
 assert.equal(inspect(f),word)
 return touches
}
export function save(name,rs){
 const file=new URL(name+'.csv',import.meta.url)
 const s=[Object.keys(rs[0]),...rs.map(Object.values)].map(r=>r.join(',')).join('\n')+'\n'
 if(process.argv.includes('--write'))writeFileSync(file,s)
 else assert(readFileSync(file,'utf8').replaceAll('\r\n','\n')===s,'Different '+name)
}
const vec=a=>[Math.cos(a),Math.sin(a)]
// The sign arrows are a rendering. A relative coordinate is needed when
// recovering from angles alone. At 90 degrees the comparison abstains.
function decode(arrows,ref){
 let bits=0
 for(const j of pins){
  const [x,y]=arrows[j],[a,b]=ref[j],dot=x*a+y*b
  if(Math.abs(dot)<1e-10)return -1
  bits|=+(dot>0)<<j
 }
 return bits
}
function slips(){
 const data=[]
 for(const error of [0,45,89,90,91,120,180])for(const who of ['common','one','all']){
  let good=0,wrong=0,open=0
  for(let word=0;word<8;word++)for(let r=0;r<360;r+=5){
   const phi=pins.map(j=>(az(j)+r)*tau/360)
   const arrows=phi.map((p,j)=>vec(p+(word>>j&1?0:Math.PI)+((who==='one'&&j!==1)?0:error*tau/360)))
   const ref=phi.map(p=>vec(p+(who==='common'?error*tau/360:0)))
   const z=decode(arrows,ref)
   if(z===word)good++
   else if(z<0)open++
   else wrong++
  }
  data.push({error,who,good,wrong,open})
 }
 save('rotation',data)
}
function main(){
 const data=[],faults=[]
 for(const layout of ['inspector','voting'])for(let h=0;h<192;h+=8){
  const start=prepare(h,layout)
  const {g,old}=start
  for(let word=0;word<8;word++){
   const s=structuredClone(start.s),f=faces(s)
   const oldWord=read(f),residue=f.map(o=>o.counter%4)
   const initial=assign(f,7),excluded=assign(f,word)
   assert.equal(assign(f,word),0)
   assert.deepEqual(f.map(o=>o.counter%4),residue)
   assert.deepEqual(read(f),oldWord)
   for(let next=0;next<8;next++){
    const trial=structuredClone(f)
    assign(trial,next)
    assert.deepEqual(read(trial),oldWord)
    assign(trial,word)
    assert.deepEqual(trial,f)
   }
   const control=structuredClone(start.f)
   wait(f,4096);wait(control,4096)
   const maxDelta=Math.max(...f.flatMap((face,j)=>['h','z','v','m'].map(k=>Math.abs(face[k]-control[j][k]))))
   assert(maxDelta<1e-9)
   assert.deepEqual(read(f),oldWord)
   assert.equal(inspect(f),word)
   const before=audit(s,g,layout,old)
   turn(f,(h+1)*tau/197,all)
   assert.deepEqual(read(f),oldWord)
   assert.equal(inspect(f),word)
   const common=audit(s,g,layout,old)
   // Break only the cross-group phase reference in a separate copy.
   const independent=structuredClone(s),q=faces(independent)
   turn(q,tau/3,outer)
   const altered=read(q)
   assert.equal(inspect(q),word)
   assert(altered[2]!==oldWord[2]&&[0,1,3].every(j=>altered[j]===oldWord[j]))
   const split=audit(independent,g,layout,old)
   for(const i of pins)for(const delta of [4,8]){
    const trial=structuredClone(f)
    for(const j of ids[i])trial[j].counter=(trial[j].counter+delta)%12
    assert.deepEqual(read(trial),oldWord)
    const result=inspect(trial)
    assert(result!==word)
    faults.push({layout,h,word,pin:i,delta,result})
   }
   const returned=rollback(s,g,layout,old)
   assert.equal(inspect(faces(s)),word)
   assert.deepEqual(read(faces(s)),oldWord)
   data.push({layout,h,word,initial,excluded,afterWait:word,afterUndo:inspect(faces(s)),maxDelta,
    protectedError:Math.max(before.gap,common.gap,split.gap,returned.gap),
    vote:oldWord[2],splitVote:altered[2],undoMapError:returned.map})
  }
 }
 save('protected',data);save('faults',faults);slips()
 console.log(data.length,'wait + undo checks. Max deviations',Math.max(...data.map(r=>r.maxDelta)),Math.max(...data.map(r=>r.protectedError)),Math.max(...data.map(r=>r.undoMapError)))
 console.log(faults.length,'coordinated counter slips',faults.filter(x=>x.result<0).length,'declines')
}
if(import.meta.main)main()
