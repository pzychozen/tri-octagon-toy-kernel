
// NGI 15. Offline pilot. Node 24. Read Nine.html strictly as data.
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
const [repo,viewer,scale='192']=process.argv.slice(2)
const count=Number(scale)
assert(Number.isInteger(count)&&count>=6&&count%6===0)
const lab=name=>import(pathToFileURL(resolve(repo,'notebook/TriOcta_Lab/web',name+'.js')).href)
const {portalPhysics:P,target}=await lab('portal-math')
const {prepared,free}=await lab('portal-gate-math')
const {rngFor}=await lab('portal-mirror')
const {panelMap,readPanels}=await lab('portal-panel')
const {frame}=await lab('cube-math')
const mesh=JSON.parse(readFileSync(resolve(repo,'notebook/043_Monster_Cube/geometry.json'),'utf8'))
const html=readFileSync(viewer,'utf8')
const initial=JSON.parse(html.split('const initial=')[1].split(',scores=')[0])
const archived=JSON.parse(html.split(',scores=')[1].split('const $=id')[0])
console.log('Archived',archived.map(r=>[r.group,r.name,r.correct]))
const {PI,sin,cos,atan2,sqrt,max,min,abs,hypot,log,floor}=Math,turn=PI*2,third=turn/3
const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i)),sum=x=>x.reduce((a,b)=>a+b,0),avg=x=>sum(x)/x.length
const mod=(n,q=3)=>((n%q)+q)%q,wrap=t=>atan2(sin(t),cos(t))
const map=panelMap(frame({vertices:mesh.shell,faces:mesh.faces}))
// Mesh premises for the midpoint-plane bound.
assert.equal(new Set(mesh.faces.flat()).size,18)
for(const [i,face] of mesh.faces.entries()){
  const normal=mesh.N[i]
  assert.equal(face.length,8)
  assert(abs(hypot(...normal)-1)<1e-12)
  const inPlane=mesh.shell.flatMap((p,k)=>abs(sum(p.map((x,j)=>x*normal[j]))-sqrt(3)/6)<1e-12?[k]:[])
  assert.deepEqual(inPlane,face.toSorted((a,b)=>a-b))
  for(const j of face)assert(abs(hypot(...mesh.shell[j])-hypot(...mesh.shell[0]))<1e-12)
}
const clone=f=>f.map(P.copy)
const gaps=f=>[[0,1],[2,3],[4,1],[5,1],[6,3]].map(([i,j])=>wrap(P.angle(f[i])-P.angle(f[j])))
const start=gaps(initial),drift=f=>max(...gaps(f).map((t,i)=>abs(wrap(t-start[i]))))
function spin(f,t,which=[2,3,6]){for(const i of which)P.transform(f[i],'turn',t)}
const branch=(f,i,j)=>mod(f[i].counter-f[j].counter)
function set(f,i,j,n){f[i].counter=mod(f[i].counter+4*mod(n-branch(f,i,j)),12)}
function write(f,[a,b]){set(f,6,3,a);set(f,2,3,b)}
const read=f=>[branch(f,6,3),branch(f,2,3)]
function panel(f){
  const z=readPanels([f[3],f[1]],map)
  assert(z.valid)
  const p=z.powers,rank=[0,1,2].sort((a,b)=>p[b]-p[a])
  assert(p[rank[0]]-p[rank[1]]>1e-10)
  return rank[0]
}
function note(f,j){spin(f,third*(j-panel(f)))}
function wait(f,n){for(const s of f)for(let i=0;i<n;i++)free(s,'Z')}
let md=0,checks=0
for(let i=0;i<9;i++)for(let j=0;j<9;j++){
  const f=clone(initial),pair=[floor(i/3),i%3],after=[floor(j/3),j%3]
  write(f,pair);assert.deepEqual(read(f),pair)
  write(f,after);note(f,mod(j));wait(f,4096)
  for(const t of [0,.231+i,third]){
    spin(f,t,[0,1,2,3,4,5,6]);assert.deepEqual(read(f),after);assert.equal(panel(f),mod(j))
    md=max(md,drift(f));checks++
  }
}
console.log('81 transitions, readings and max gap change',checks,md)
// Solve the three eligibility windows on the 37-site mesh.
const ids=[3,10,0],angle=PI/180
function allowed(i,t){
  const a=.885/(2*cos((mod(t/third,1)-.5)*third)),c=a*cos(t),s=a*sin(t)
  const sites=[...mesh.shell,...mesh.shell.map(([x,y,z])=>[c*x-s*y,s*x+c*y,a*z]),[0,0,0]]
  const p=sites[i],q=sites[19]
  return sites.every((x,j)=>j===i||j===19||sum(x.map((v,b)=>(p[b]-v)*(q[b]-v)))>1e-11)
}
const arcs=ids.map((id,i)=>{
  const center=(75+120*i)*angle
  function root(dir){
    let a=center,b=a+dir*80*angle
    assert(allowed(id,a)&&!allowed(id,b))
    for(let j=0;j<45;j++){const m=(a+b)/2;if(allowed(id,m))a=m;else b=m}
    return (a+b)/2
  }
  const l=root(-1),h=root(1)
  return {l,h,t:(l+h)/2}
})
// indices 0..2 avoid that address. 3..5 favor the common favorite. 6 is uniform.
function schedule(a){
  const t=arcs[a%3].t,r=a===6?0:a<3?-.75:.75
  const T=x=>(x+r*(cos(t)*sin(x)+sin(t)*(1-cos(x))))/turn
  const gate=arcs.map(z=>arr(360,i=>+((i+.5)/360>=T(z.l)&&(i+.5)/360<T(z.h))))
  const opportunities=arr(30,n=>gate.map(g=>g.slice(12*n,12*n+12).indexOf(1)))
  const n=arr(3,j=>sum(opportunities.map(p=>+(p[j]!==-1))))
  assert(min(...n)>0)
  for(const p of opportunities)assert(p.filter(i=>i>=0).length<=1)
  return {gate,opportunities,n}
}
const tables=arr(7,schedule)
console.log('Opportunities per 30-packet turn',tables.map(q=>q.n))
const senders=arr(4,i=>prepared('A',0,i,'Z')),signs=[-1,1]
function templates(a){
  return signs.map(sign=>{
    const s=P.copy(a);P.transform(s,'scale',.01*sign)
    return arr(12,()=>{const p=P.gate(s.h);free(s,'Z');return p})
  })
}
const library=senders.map(templates)
function move(b,p){
  const h=b.h-target
  P.step(b,0,-.30*h-.10*h*p,.8,'Z')
}
function observer(record,loss,coin){
  const mask=[]
  for(let i=0;i<12;i++){
    const [h,v]=record[i],[,nextV,z]=record[i+1],x=h-target
    const r=nextV-.8*v-.05*z+.30*x
    mask.push(+(abs(r+.10*x)<abs(r)))
  }
  if(!mask.some(Boolean))return {pick:coin,mask}
  const choices=[]
  for(let c=0;c<2;c++){
    const scores=[]
    for(const trace of library[c]){
      let [h,v]=record[0],cost=0
      for(let i=0;i<12;i++){
        const [a,b,z]=record[i+1],x=h-target
        v=.8*v+.05*z+(-.30*x-.10*x*mask[i]*trace[i]);h+=v
        cost+=((a-h)*1e9)**2+((b-v)*1e9)**2
      }
      scores.push(cost)
    }
    loss[c]+=min(...scores)
    choices.push(scores[1]<scores[0]?1:-1)
  }
  return {pick:choices[+(loss[1]<loss[0])],mask}
}
// No true route, context or sign is available to the following selector functions.
function vote(hits,opportunities,[a,b]){
  const x=hits[a]*opportunities[b],y=hits[b]*opportunities[a]
  return x===y?2:x<y?0:1
}
const trust=f=>branch(f,4,1)-1
function decision(q,v,t){
  if(q[0]===q[1])return q[0]
  if(v===2||t===0)return 3+3-q[0]-q[1]
  return q[t===1?v:1-v]
}
function choose(f){return decision(read(f),panel(f),trust(f))}
function update(f,hits,n){
  const prev=panel(f),now=vote(hits,n,read(f))
  const increment=prev===2||now===2?0:(prev===now?1:-1)
  set(f,4,1,max(0,min(2,trust(f)+1+increment)))
  note(f,now)
}
// The second learner estimates next-turn rates conditional on the preceding vote.
function learn(st,hits,n,pair){
  if(st.v!==2){
    const a=pair[st.v],b=pair[1-st.v]
    st.same+=hits[b]/n[b]-1/3
    st.flip+=hits[a]/n[a]-1/3
  }
  st.v=vote(hits,n,pair)
}
function use(st,pair){
  return decision(pair,st.v,max(st.same,st.flip)<=0||st.same===st.flip?0:st.same>st.flip?1:-1)
}
const modes=['one','uniform','favorite','persist','trit','rate','cue']
const U=1,F=2,V=3,G=4,R=5,C=6
const loop=40,N=30*loop
function run(i,seed,switchP,favP=.50,rareP=.05){
  const rand=rngFor(seed+977*i),gauss=()=>1e-9*sqrt(-2*log(1-rand()))*cos(turn*rand())
  const a=i%3,b=(a+1+floor(i/3)%2)%3,pair=[a,b],fav=3-a-b
  const f=clone(initial)
  spin(f,turn*rand(),[0,1,2,3,4,5,6])
  write(f,pair);note(f,2);set(f,4,1,1)
  wait(f,4096);assert.deepEqual(read(f),pair);assert.equal(panel(f),2)
  const receivers=modes.map((_,k)=>k===G?f[3]:P.copy(f[3]))
  const costs=modes.map(()=>[0,0]),score=modes.map(()=>0),tally=modes.map(()=>[0,0,0])
  const trace=[]
  let world=+(rand()<.5),prev=2,sl=0,sv=2,wrong=0,maskErr=0
  const st={v:2,same:-1/3,flip:-1/3}
  const source=P.copy(senders[floor(4*rand())])
  const row=(s,x,y)=>[s.h+x,s.v+y,s.z]
  for(let t=0;t<loop;t++){
    // Each uncued action is committed before the new context draw.
    const local=read(f)
    const actions=[local[0],6,decision(local,2,0),decision(local,prev,1),choose(f),use(st,local)]
    assert.equal(actions[G],decision(pair,sv,sl))
    const pSwitch=Array.isArray(switchP)?switchP[+(t>=20)]:switchP
    if(t>0&&rand()<pSwitch)world=1-world
    actions.push(pair[world])
    const seen=modes.map(()=>[0,0,0])
    actions.forEach((a,k)=>tally[k][a>=3?2:a===pair[world]?0:1]++)
    const cmd=actions.map(a=>tables[a])
    const prior=score.slice(),mode=trust(f)
    const category=actions[G]>=3?2:actions[G]===pair[world]?0:1
    for(let n=0;n<30;n++){
      const z=rand(),route=z<favP?fav:z<favP+rareP?pair[world]:pair[1-world]
      const sign=rand()<.5?-1:1,coin=rand()<.5?-1:1
      P.transform(source,'scale',sign*.01)
      const ex=gauss(),ey=gauss(),data=receivers.map(s=>[row(s,ex,ey)])
      for(let j=0;j<12;j++){
        const prox=P.gate(source.h);free(source,'Z')
        const x=gauss(),y=gauss(),u=n*12+j
        for(let k=0;k<modes.length;k++){
          const s=receivers[k]
          move(s,cmd[k].gate[route][u]?prox:0)
          data[k].push(row(s,x,y))
        }
        for(const h of [0,1,2,4,5,6])free(f[h],'Z')
      }
      for(let k=0;k<modes.length;k++){
        const obs=observer(data[k],costs[k],coin)
        for(let j=0;j<3;j++){
          const m=cmd[k].opportunities[n][j]
          if(m!==-1)seen[k][j]+=obs.mask[m]
        }
        // External grader only.
        score[k]+=+(obs.pick===sign)
        for(let s=0;s<12;s++)maskErr+=+(obs.mask[s]!==cmd[k].gate[route][n*12+s])
      }
    }
    trace.push({mode,category,score:score.map((x,k)=>x-prior[k])})
    prev=vote(seen[V],cmd[V].n,local)
    learn(st,seen[R],cmd[R].n,local)
    update(f,seen[G],cmd[G].n)
    const x=vote(seen[G],cmd[G].n,pair)
    if(x!==2&&sv!==2)sl=max(-1,min(1,sl+(sv===x?1:-1)))
    sv=x
    assert.equal(panel(f),sv);assert.equal(trust(f),sl)
    if(read(f).some((x,j)=>x!==pair[j]))wrong++
    md=max(md,drift(f))
  }
  return {score,tally,wrong,maskErr,trace}
}
function test(name,...args){
  const rows=arr(count,i=>run(i,...args))
  const contrast=(k,j)=>{
    const x=rows.map(r=>(r.score[k]-r.score[j])*100/N)
    const d=avg(x),z=1.96*sqrt(avg(x.map(q=>(q-d)**2))/(rows.length-1))
    return [d,d-z,d+z].map(a=>+a.toFixed(4))
  }
  console.log(name,'n',count*N)
  modes.forEach((m,k)=>{
    const s=sum(rows.map(r=>r.score[k]))
    console.log(m,s,(s*100/(count*N)).toFixed(4),arr(3,j=>sum(rows.map(r=>r.tally[k][j]))))
  })
  console.log('vs favorite, pp [mean,low,high]',contrast(G,F),contrast(R,F),
   'vs one',contrast(G,0),contrast(R,0))
  console.log('word, mask errors',sum(rows.map(r=>r.wrong)),sum(rows.map(r=>r.maskErr)),'max drift',md)
  assert(rows.every(r=>!r.wrong));assert(md<1e-10)
  if(Array.isArray(args[1])){
    for(const [a,b] of [[0,20],[20,21],[21,22],[22,23],[23,24],[24,40],[20,40]]){
      const w=rows.flatMap(r=>r.trace.slice(a,b))
      console.log('Phase',a+1,b,'follow/uncertain/invert',[-1,0,1].reverse().map(d=>w.filter(q=>q.mode===d).length),
        'right/wrong/neutral',arr(3,j=>w.filter(q=>q.category===j).length),
        'percent',modes.map((_,j)=>(100*avg(w.map(q=>q.score[j]))/30).toFixed(3)))
    }
  }
}
test('persistent',1500001,.10)
test('random',2600003,.50)
test('alternating',3700007,1)
test('secondary mix',4800011,.10,.52,.12)
test('unannounced change',5900011,[.1,1])
// Storage audit. Four trits are codewords, not four independently trained tasks.
function encode(f,[a,b,v,r]){
  write(f,[a,b]);note(f,v);set(f,4,1,r)
}
const decode=f=>[...read(f),panel(f),trust(f)+1]
const words=arr(81,k=>arr(4,j=>floor(k/(3**j))%3))
let transitions=0,rawDrift=0
for(const word of words){
  const f=clone(initial)
  encode(f,word);wait(f,4096)
  spin(f,1.19,[0,1,2,3,4,5,6])
  assert.deepEqual(decode(f),word)
  rawDrift=max(rawDrift,drift(f))
  for(const next of words){
    const z=clone(f);encode(z,next)
    assert.deepEqual(decode(z),next);transitions++
    rawDrift=max(rawDrift,drift(z))
  }
}
console.log('Four-trit words held, immediate rewrites, old angle error',words.length,transitions,rawDrift)
assert(rawDrift<1e-10)
