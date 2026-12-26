// NGI 25. Randomized one-off restart trials with only chosen feedback.
// The actor has no access to the upper world, response rule, donor or seed.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {gzipSync,gunzipSync} from 'node:zlib'
import {scene,pair,episode,full,cheap,knock,mod,hit,N,blank,coin} from '../pilot/decide.mjs'
import {cell,create,update,record,value} from '../../NGI_10_20261225/decide.mjs'
const dir=process.argv[2],write=process.argv.includes('--write')
const cut=.03,min=24
const fit={plain:[],strength:[],doubt:[]}, forecasts=[],reallocations=[]
const decisions=['run,t,phase,clue,strong,count,propensity,sent,heard']
const trainRows=[],testRows=[]
function save(name,data){
  const file=new URL(name,import.meta.url)
  const raw=typeof data[0]==='string'?data:[Object.keys(data[0]),...data.map(Object.values)].map(a=>a.join(','))
  const text=raw.join('\n')+'\n',zip=name.endsWith('.gz')
  if(write)writeFileSync(file,zip?gzipSync(text):text)
  else assert.equal((zip?gunzipSync(readFileSync(file)):readFileSync(file)).toString().replaceAll('\r','')===text,true,name)
}
// NGI 10 angle convention. Use the current x,n to evaluate the numeric
// table and reconstruct the same cell from its quadrant representation.
function angular(x,n){
  const rho=Math.sqrt(3)/2,v=Math.acos(rho*x)/2
  const theta=[v,Math.PI-v,Math.PI+v,2*Math.PI-v][n]
  return cell(Math.cos(2*theta)/rho,Math.floor(theta/(Math.PI/2)))
}
function locate(arm,a){
  const k=a.phase+12*a.clue
  return k+24*(arm==='plain'?0:arm==='strength'?a.bin%5:a.bin)
}
function select(arm,a){
  const z=fit[arm][locate(arm,a)]
  if(z&&Math.min(z[0],z[2])>=min)return z
  return arm==='doubt'?select('strength',a):arm==='strength'?select('plain',a):[0,0,0,0]
}
function payoff(s){return (s[3]+2)/(s[2]+4)-(s[1]+2)/(s[0]+4)}
function learner(method,D,id){
  const mind=create('study','free',cut,null)
  const slots=[],recommended=new Uint8Array(N),log={offers:0,knocks:0,responded:0,surprised:0,changed:0,angleChecks:0}
  let latest=-1e6,evidence=-1e6,next=0,pending=null
  return {log,slots,recommended,finish(){if(pending&&method==='train')decisions.push([id,pending.t,pending.phase,pending.clue,pending.bin%5,pending.n,.5,pending.send,''].join(','))},act(t,eligible,heard,wasEligible){
    if(heard){latest=t;if(!wasEligible)evidence=t}
    if(pending&&pending.t+2*D===t){
      const a=pending,y=+heard
      if(method==='train'){
        for(const arm in fit){
          const k=locate(arm,a)
          fit[arm][k]??=[0,0,0,0]
          record(fit[arm],k,a.send,y)
        }
        decisions.push([id,a.t,a.phase,a.clue,a.bin%5,a.n,.5,a.send,y].join(','))
      }
      if(method==='audit'){
        const z=select('doubt',a),idx=+(value(z)>cut)*2+a.send
        const f=forecasts[idx]??={recommended:idx>>1,sent:a.send,n:0,expected:0,heard:0,immediateEffects:0}
        f.n++;f.expected+=(z[2*a.send+1]+2)/(z[2*a.send]+4);f.heard+=y
      }
      log.responded+=a.send*y
      update(mind,{freeze:false},2*y-1)
      pending=null
    }
    if(!eligible)return 0
    if(t-latest<=24)return 1
    if(t<next)return 0
    assert.equal(pending,null)
    next=t+48 // charged and withheld opportunities have the same cooldown
    const {x,n}=mind,bin=cell(x,n),a={t,phase:t%12,clue:+(t-evidence<=480),n,bin}
    let send
    if(method==='audit')recommended[t]=1+ +(value(select('doubt',a))>cut)
    if(method==='train'||method==='audit')send=+(coin(id,0,0,t,method==='train'?177:178)<.5)
    else{
      const z=select(method,a)
      send=+(value(z)>cut)
      if(method==='doubt'){
        const g=angular(x,n)
        assert.equal(g,bin)
        assert.equal(send,+(payoff(select(method,{...a,bin:g}))>cut))
        log.angleChecks++
        log.changed+=+(send!==+(value(select('strength',a))>cut))
      }
    }
    log.offers++;log.knocks+=send;log.surprised+=+(n>0)
    slots.push(t);pending={...a,send}
    return send
  }}
}
// Minimal replay adapted from pilot/decide.mjs. Only the due contact is visible.
// A flight sent at t has no influence on any observation before t+2D.
const direct=[0,0]
function simulate(e,mode,donor,method,id){
  const {L,Uexit,flags,replyOnly,D,b}=e
  const actor=learner(method,D,id),acts=new Int8Array(N)
  const tape=blank(),heard=blank()
  for(let m=0;!replyOnly&&m<D;m++)if(Uexit[m]>=0)tape[m]=mod(Uexit[m]-1)
  let p=1,q=1,launch=0,effects=0,traffic=0
  for(let t=b;t<N;t+=2){
    const j=L.pin[t],d=heard[t]=hit(L,t,t<D?-1:tape[t-D])
    if(d>=0){traffic++;if(j===d)p=-p}
    const a=acts[t]=actor.act(t,j>=0,d>=0,t>=2*D&&L.pin[t-2*D]>=0)
    launch+=a
    const m=t+D
    if(m>=N)continue
    const u=Uexit[m],k=mod(j-p),live=(flags[m]^mode)===1
    if(!live){q=donor.qpost[m];tape[m]=donor.tape[m];continue}
    const flip=a&&u===k
    if(flip)q=-q
    if(u>=0&&(!replyOnly||a&&(e.upperReach[m]&(1<<k))))tape[m]=mod(u-q)
    if(flip&&m+D<N&&hit(L,m+D,tape[m])>=0){
      effects++
      // Grader-only annotation, kept outside learner and never used by fit.
      if(method==='audit'&&actor.recommended[t])direct[actor.recommended[t]-1]++
    }
  }
  actor.finish()
  const {slots,log}=actor
  const row={launch,traffic,effects,...log,net100:100*effects-launch-2*log.knocks}
  if(method==='doubt'||id%97===0){
    const ref=episode(e,mode,{kind:'plan'},donor,acts)
    for(const k of ['launch','traffic','effects'])assert.equal(ref.log[k],row[k])
    assert.deepEqual(ref.heard,heard)
  }
  return {row,slots,acts}
}
// Reallocate only paid tries among that same run's quiet candidate times.
// The ordinary launch plan stays fixed. This is an offline budget control.
function shuffle(e,mode,donor,id,{row,slots,acts},rep){
  const plan=acts.slice()
  for(let i=slots.length-1;i>0;i--){
    const a=slots[i],b=slots[Math.floor((i+1)*coin(id,0,0,i,179+rep))]
    ;[plan[a],plan[b]]=[plan[b],plan[a]]
  }
  const r=episode(e,mode,{kind:'plan'},donor,plan).log
  assert.equal(row.launch,r.launch)
  assert.equal(row.knocks,slots.reduce((v,t)=>v+plan[t],0))
  return wrap({...r,knocks:row.knocks})
}
function wrap({launch,traffic,effects,knocks}){
  return {launch,traffic,effects,offers:'',knocks,responded:'',surprised:'',changed:'',angleChecks:'',net100:100*effects-launch-2*knocks}
}
const ref={recent:cheap(24),repeat:knock(48),expiry:{...knock(48),stop:'exact',ttl:480},stop:{...knock(48),stop:'exact'}}
function cohort(base,train){
  let id=0
  const rows=train?trainRows:testRows
  for(let seed=base;seed<base+128;seed++){
    const T=pair(seed,dir)
    for(const D of [18,19,20])for(const b of [0,1])for(const calendar of ['paired','free']){
      const env=scene(T,seed,D,b,calendar)
      for(const replyOnly of [false,true]){
        const e={...env,replyOnly},donor=episode(e,2,full)
        for(const mode of [0,1]){
          const record=(method,row)=>rows.push({id,seed,D,b,calendar,reply:+replyOnly,mode,method,...row})
          for(const [name,pol] of Object.entries(ref))record(name,wrap(episode(e,mode,pol,donor).log))
          for(const method of train?['train']:['audit','plain','strength','doubt']){
            const result=simulate(e,mode,donor,method,id)
            record(method,result.row)
            if(method==='doubt')for(let rep=0;rep<8;rep++){
              const z=shuffle(e,mode,donor,id,result,rep)
              if(!rep)record('shuffle',z)
              const bucket=reallocations[rep]??={rep,n:0,launch:0,knocks:0,shuffled:0,policy:0,difference:0}
              bucket.n++;bucket.launch+=z.launch;bucket.knocks+=z.knocks
              bucket.shuffled+=z.effects;bucket.policy+=result.row.effects
              bucket.difference+=result.row.effects-z.effects
            }
          }
          id++
        }
      }
    }
  }
  assert.equal(id,6144)
}
cohort(75100,true)
const fits=[]
for(const [arm,table] of Object.entries(fit))table.forEach(([skip,heardSkip,buy,contact],k)=>{
  fits.push({arm,k,skip,heardSkip,buy,heardBuy:contact,
    eligible:+(Math.min(skip,buy)>=min),gain:value(table[k])})
  Object.freeze(table[k])
})
save('assignments.csv.gz',decisions)
save('fit.csv',fits)
cohort(155100,false)
for(const f of forecasts)if(f.sent)f.immediateEffects=direct[f.recommended]
save('calibration.csv',forecasts)
save('shuffles.csv',reallocations)
save('training.csv.gz',trainRows)
save('test.csv.gz',testRows)
const summary=[],lift=[]
function totals(rows,method,reply){
  const z={method,reply,n:0}
  for(const r of rows)if(r.method===method&&(reply===2||r.reply===reply)){
    z.n++
    for(const k of ['launch','traffic','effects','offers','knocks','responded','surprised','changed','angleChecks','net100'])
      z[k]=(z[k]??0)+Number(r[k])
  }
  return z
}
for(const method of new Set(testRows.map(r=>r.method)))for(const reply of [0,1,2]){
  const q=totals(testRows,method,reply)
  const train=totals(trainRows,method in ref?method:'train',reply)
  summary.push({...q,trainingNet:train.net100/100,testNet:q.net100/100,lifetime:(q.net100+train.net100)/100})
}
for(const baseline of ['recent','repeat','expiry','stop','plain','strength','shuffle']){
  const z=Array(128).fill(0)
  for(const r of testRows)if(r.method==='doubt'||r.method===baseline)z[r.seed-155100]+=r.net100*(r.method==='doubt'?1:-1)
  const total=z.reduce((a,b)=>a+b,0),peak=Math.max(...z),least=Math.min(...z)
  lift.push({baseline,gain:total/100,wins:z.filter(x=>x>0).length,losses:z.filter(x=>x<0).length,
    ties:z.filter(x=>x===0).length,best:peak/100,worst:least/100,omitBest:(total-peak)/100,omitWorst:(total-least)/100})
}
save('summary.csv',summary)
save('paired.csv',lift)
console.log('Verified randomized offers',decisions.length-1,'censored',decisions.filter(x=>x.endsWith(',')).length,'and held-out replays',testRows.length)
