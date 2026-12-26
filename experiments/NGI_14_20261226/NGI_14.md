# NGI 14 · One of three openings

**Research handoff for Hilmir and Codex · 26 December 2026**

**Yes, in the isolated Research 042 model.** I stored the identity of the opening to avoid in the common phase of three existing outer triads. The seven-triad NGI 11 pilot kept its five relative phase measurements. A second solution uses an existing pair of 12-position counters. Either solution was sufficient on its own. Both use explicit writes and readers. Each consumes a degree of freedom that other tasks might need.

**Recommendation for the next local run.** Start with the common rotation and test it against the actual protected-state and undo scripts. Run the counter implementation independently as a control. Evaluate agreement between the two as an optional way to refuse a damaged lesson. Keep this an isolated observer until the absolute-phase and synchronization audit is complete.

## 1. What is being remembered?

The material order is O3, O10, O0, each paired with I1. Given the three registered teaching durations, store the index $k$ of the unique shortest one. Replay the fixed-strength schedule $w=-0.75e_k$, where $e_k$ points at that opening's center. For a near-tie, decline to write unless the count gap exceeds the timing uncertainty.

A trit has three possible values. It holds the avoided label. It does not specify the full learned vector, a fourth neutral state, an earlier lesson for undo, or confidence in the current lesson. The trit and the branch choice of a numerical three-way switch have the same information capacity.

I parsed all 192 teachers and 2,304 registered replays in Relay.html. The shortest count identified the 5% route in every replay. The smallest separation from the next shortest count was 15 ticks. A count error bounded by seven ticks on each opening would leave the minimum unique in this bank, given correct order. The script also sums the recorded per-teacher delivery totals and checks them against the viewer.

The receiver in this pilot starts from **already ordered pulse counts**. The six-pulse NGI 09 introduction and subsequent registration are still required for a listener that starts without that ordering. In particular, consistently labeling the wrong physical route can defeat both encodings.

## 2. Encoding A · turn the occupied faces together

Use the phase dependencies of the earlier NGI 11 seven-triad pilot, with zero-based indices.

| Preserved information | Relative measurements |
|---|---|
| Inner and outer base gaps | 0 relative to 1, 2 relative to 3 |
| Two adviser scores and their surprise counts | 4 and 5 relative to 1 |
| Inspector calibration | 6 relative to 3 |

This divides the faces into two groups, {0,1,4,5} and {2,3,6}. A common turn of **2, 3 and 6** leaves all five listed differences unchanged. Rotating only 2 and 3 changes the inspector reading. In the pilot that omission broke the old inspector angle in all 192 injected cases.

Take the balanced complex sum of reference face 3. The installed phase chart assigns the three registered panel directions $u_j$ to the three material labels. Read the index of the largest projection of that sum onto $u_j$. If that index is $a$, multiply the three oscillators on each of faces 2, 3 and 6 by the same factor

$$
\exp\!\left(\frac{2\pi i}{3}(k-a)\right).
$$

This turns the reference into sector $k$ while retaining its offset from the sector center. The third harmonic of its phase stays fixed. Each affected within-group product $z_i\overline{z_j}$ stays fixed. Under the free 042 equations, rotating every oscillator in a triad commutes with its update when the radii and circular mean direction are defined. Common phase drift of the unrotated trajectory can still move the reference across a sector boundary. I used settled preparations and checked the outcome.

**Access matters.** The sector reader projects a common phase onto a fixed local phase chart. The relative panel powers alone cannot see a common rotation. This requires a registered local axis and permission to read the balanced sum. It is a proposed phase operation, with no assumption that the folded shell rotates as a rigid body.

**The important failure.** The raw signed product of reference face 3 changed by more than $10^{-10}$ in 122 of 192 writes. The pilot uses zero-clamped accumulators and a spring driven by proximity. Historical phase-sensitive observers can distinguish these rotations. An old task that requires the absolute bearing, signed product, or an inter-group difference may already own this coordinate. For any such task, test the counter version first.

## 3. Encoding B · the three equivalent positions of the drive

The existing Lab code advances an integer counter $c$ modulo 12. The drive contains the factor

$$
D(c)=\cos\big(3(c\pi/6-0.244)\big).
$$

The three positions $c,c+4,c+8$ are 120° apart and give exactly the same drive in real arithmetic. Use the two existing outer counters $c_2,c_3$. Read $k=(c_2-c_3)\bmod3$. If the desired label is $k'$ and the current label is $k$, write

$$
c_2\leftarrow[c_2+4((k'-k)\bmod3)]\bmod12.
$$

This works because $4\equiv1\pmod3$. The old counter residue modulo four stays fixed. As long as the two faces advance together, their difference is conserved through wraparound. For a geometric readout, compare the fourth harmonic of their phase difference with the three panel directions. The three squared powers $2+2\cos(4(c_2-c_3)\pi/6-2\pi j/3)$ are 4 at the matching label and 1 at the other two.

This is digital state already present in the 042 simulator. The experiment adds counter access and a write. The spring alone cannot recover the hidden branch from the drive. All 5,184 combinations of initial counters, target labels and 12 subsequent positions passed. The maximum difference between the two computed cosine factors was about $10^{-15}$. Floating-point identity is therefore too strong a requirement. Resetting both counters to their mod-four residues lost 124 of the 192 stored labels. A one-update lag in just one counter misread every label. Advancing the second counter restored them.

## 4. Can the same faces still do useful work?

### 4.1 Fresh delivery

For each teacher I prepared a new set of seven historical 042 triads and assigned five synthetic relative-angle fixtures. I wrote each candidate from the archived teacher's registered counts, let the cells run for 4,096 disconnected updates and kept the same cells alive for 1,200 new signed messages. The two storage implementations were separate matched runs. A fixed three-way label and uniform timing used matched receiver copies as controls. The scripts do not add persistent triads to the seven-cell model. Experimental copies, a new payload sender and decoder state are separate resources.

| Storage or policy | Correct of 230,400 | Accuracy |
|---|---:|---:|
| Common outer phase, seven triads | 138,507 | 60.116% |
| Relative counter branch, seven triads | 138,507 | 60.116% |
| Explicit three-way label | 138,507 | 60.116% |
| Uniform timing | 134,019 | 58.168% |

Both codes matched the explicit label **decision by decision**. The gain over uniform was 4,488 correct signs, or 1.948 percentage points. The approximate paired 95% interval across 192 histories was 1.827–2.069 points. That gain comes from routing. Storing the same label in geometry gave no accuracy advantage over the explicit label. The original NGI 13 total of 138,533 belongs to the supplied stream. These are fresh draws.

The balanced 50/45/5 demand, 12-tick signs at ±1% amplitude, 360-tick turn, spring-only coupling and $10^{-9}$ Gaussian position and velocity readout noise follow the supplied methods. I used exact local drive, known packet boundaries, a precomputed isolated-impulse template for each sign and counter class, and accumulated trajectory error for parity. The decoder receives the local trajectory and an independent fallback coin. The environment uses the requested route to enable the spring. Each storage policy rereads its own label at each packet. Sender and receiver continue through the stream without resets. The final parity estimates matched all 192 histories in each arm.

All 12 registered variants for each teacher gave the same shortest label. The script caches identical writes, giving 192 distinct paired holds and 2,304 input comparisons. During the holds, reissues and delivery, the maximum error at the monitored checkpoints in the five relative-angle fixtures stayed below $7.1\times10^{-15}$ radians. Reissuing a known previous label worked. A single trit cannot reconstruct a forgotten earlier label.

### 4.2 Rewriting while the older inspector works

I also replayed the earlier NGI 11 pilot with both encodings active on the same seven triads. At each paid check it updates the inspector, writes the next archived route and runs 4,096 free updates on all seven triads. Each skip advances them once.

- All 103,738 inspection and route decisions matched a separate scalar policy.
- There were 4,146 writes, including 2,848 changes of phase sector.
- The maximum measured inspector discrepancy was below $3.3\times10^{-14}$ radians. The two original base gaps stayed within $7.3\times10^{-15}$ radians.

This replay updates old opinions and the inspector on a separate decision stream. It uses the earlier pilot's zero tolerance of $10^{-12}$. It does not run the joined delivery experiment simultaneously. The original local guarded-edit fixtures, maps and strict undo scripts were unavailable here. Checking five relative angles does not certify those operations.

## 5. Can the clock catch a damaged lesson?

Writing both codes costs two existing degrees of freedom. Compare their decoded labels before applying a preference. If they disagree, abstain and use uniform timing. Do not assume which one is right.

| Injected fault in 192 synthetic fixtures | Correct | Abstain | Wrong |
|---|---:|---:|---:|
| None | 192 | 0 | 0 |
| Common outer turn of +120° | 0 | 192 | 0 |
| One counter advanced by one | 0 | 192 | 0 |
| One counter advanced by four | 0 | 192 | 0 |
| Common outer turn of +5° | 184 | 8 | 0 |
| Common turn and matching branch change | 0 | 0 | 192 |
| Miswire the destination after the check | 0 | 0 | 192 |

These are immediate injected faults. A shared error can pass both readers. A turned reference can also be close to a sector edge. In the preserved-offset version, 16 of 192 fixtures were within 5° of a boundary. Centering the reference explicitly gave no errors under +59° and 192 errors under +61°. Centering overwrites the prior within-sector offset. Only consider it if that quantity is free. Reject invalid sums and unresolved ties in a live controller.

## 6. One threshold for a stale lesson

Write $d_0=W/(2\pi)$ and $L=0.75\sin(W/2)/\pi$ for the common NGI 13 angular width $W$. The avoided route receives $d_0-L$ of a turn, about **3.82%**. Each of the others receives $d_0+L/2$, about **19.03%**. If $p_k$ is the request share of the avoided route, then

$$
\boxed{\text{demand-weighted contact}-d_0=\frac{L}{2}(1-3p_k)}.
$$

The whole gain changes sign at **one third**. A 60-request block needs only the count for the avoided label. At 20 the contact advantage vanishes. At 21 or more, prefer uniform motion for the next block if that block is expected to resemble the last one. Keep the stored lesson intact. This needs temporary counting, a known block boundary and a choice for the next block.

I checked all 5,673 label and three-count combinations totaling 60. For independent requests, the exact binomial probability of exceeding 20 is approximately $5.68\times10^{-13}$ at true share 5% and 95.54% at 45%. These are model probabilities for a complete block. They are independent of how reliably a particular bit is decoded. Test their usefulness on continuous streams with bursts and unequal noise.

## 7. Local replication request for Codex

1. Reproduce the appendix independently. Trace every consumer of the outer absolute phases and counters in the seven-triad guarded configuration. Check both inspector and provisional-vote layouts separately. Record all labels, rotations, counter changes and temporary state.
2. Feed each candidate the actual NGI 09 introduction and raw teaching turn on the same surviving receiver. Handle clipped runs and uncertain or tied minima. Run the original NGI 13 matched delivery and strict undo fixtures, including signs, gains, margins, map and width recovery. Keep original scripts read-only. Test whether the receiving clock has permission within the model to read a fixed panel axis or both local counters.
3. Compare geometry alone, counters alone, agreement, an explicit trit, uniform service and the original two-extra-triad copy. Price startup, observation, writable state, motion and abstentions. Check common rotation, independent phase drift, restart, one missing local update, a shared 120° error and long unreset streams. Include a full-phase observer as an intentional counterexample.
4. Test the one-third rule with hidden switches, ordinary traffic, correlated bursts, swapped labels and a return to the first distribution. Store the original preference throughout. Measure correct signs per total update, delays, false pauses, stale service and changes to every original protected output.
5. Keep the experiment standalone. Report which previously unused coordinate has become occupied and where it cannot safely be shared. If both candidates interfere, preserve the original storage baseline.

## Reproduce the pilot

Node 24.24.0. I used the [historical Lab source at 9ef7dec](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/9ef7dec6ea3b7a8d7e7f3f67ddd6896697bf69ae/notebook/TriOcta_Lab/web), its Research 043 geometry and the supplied NGI 13 Relay.html. Input SHA-256 for the viewer is 81589436da20a623c42c2dded6e787c57bab8080e4f1cc5a0564121b590cb3a9. The viewer is parsed as text. The original training bank and source scripts are not needed to run this pilot. The algorithm description comes from the supplied NGI 13 research, orientation and methods notes.

From a new study folder next to the toy checkout and NGI 13 folder, place NGI_14.md there and run in Command Prompt.

~~~cmd
python -c "from pathlib import Path; s=Path('NGI_14.md').read_text(encoding='utf-8'); Path('pilot14.mjs').write_text(s.split('// BEGIN '+'PILOT14')[1].split('// END '+'PILOT14')[0],encoding='utf-8')"
node pilot14.mjs ..\.. ..\NGI_13_20261226\Relay.html
~~~

The script creates no output files. The label and uniform arms are controls. The geometry and counter arms use only their own live read at the beginning of each packet. The grader can access the answer to check them. Logs labeled Archived are supplied results. Logs labeled Fresh are independent draws using the archived demand roles. Tiny floating-point differences across runtimes are possible.

### Runnable appendix

~~~js
// BEGIN PILOT14
// NGI 14. Offline simulation, Node 24. Input viewer is read as data only.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
const [repo,viewer]=process.argv.slice(2)
const lab=name=>import(pathToFileURL(resolve(repo,'notebook/TriOcta_Lab/web',name+'.js')).href)
const {portalPhysics:P,target}=await lab('portal-math')
const {prepared,free}=await lab('portal-gate-math')
const {receiverPair,startRows,rngFor}=await lab('portal-mirror')
const {panelMap,readPanels}=await lab('portal-panel')
const {frame}=await lab('cube-math')
const mesh=JSON.parse(readFileSync(resolve(repo,'notebook/043_Monster_Cube/geometry.json'),'utf8'))
const {examples,arcs,ids,shell,faces,models}=JSON.parse(readFileSync(viewer,'utf8').split('const DATA=')[1].split('\n')[0])
assert.deepEqual(ids,[3,10,0]);assert.deepEqual(shell,mesh.shell);assert.deepEqual(faces,mesh.faces)
const map=panelMap(frame({vertices:shell,faces}))
const {PI,cos,sin,atan2,abs,min,max,hypot,sqrt,log,floor}=Math,turn=2*PI,third=turn/3,deg=PI/180
const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i)),sum=x=>x.reduce((a,b)=>a+b,0),avg=x=>sum(x)/x.length
const mod=(x,n)=>((x%n)+n)%n,wrap=x=>atan2(sin(x),cos(x)),gap=(x,y)=>abs(wrap(x-y))
const argmax=xs=>xs.indexOf(max(...xs))
function shortest(counts){
  const m=min(...counts)
  assert.equal(counts.filter(n=>n===m).length,1)
  return counts.indexOf(m)
}
const bank=examples.flatMap(r=>r.checks.map(([k,d,h,t])=>({r,k,d,x:t.split(' ').map(Number)})))
const want=r=>mod(r.f-r.d,3)
assert.equal(bank.length,2304)
console.log('Viewer checks, correct minimum, smallest tick margin',bank.length,
 bank.filter(({r,x})=>shortest(x)===want(r)).length,min(...bank.map(({x})=>x.toSorted((a,b)=>a-b)[1]-min(...x))))
for(const row of models.filter(r=>r.kind==='stable')){
  const n=sum(examples.map(r=>Object.fromEntries(r.trial)[row.policy]))
  assert.equal(n,row.correct);console.log('Archived',row.policy,n)
}
// O3, O10 and O0 are assigned to the positive 120 degree order of the panel axes.
// This phase convention is installed once. The axes stay fixed across lessons.
const panel=map.weights.map(([x,y])=>atan2(y,x))
for(let i=0;i<3;i++)assert(gap(panel[i],third*i)<1e-12)
const group=[2,3,6],protectedPairs=[[0,1],[2,3],[4,1],[5,1],[6,3]]
const rotate=(f,angle,idx=group)=>{for(const i of idx)P.transform(f[i],'turn',angle)}
function geometric(f){
  const X=sum(f[3].x),Y=sum(f[3].y)
  assert(hypot(X,Y)>1e-10)
  return argmax(map.weights.map(([x,y])=>x*X+y*Y))
}
function writeGeom(f,j,center=false){
  const a=center?wrap(panel[j]-P.angle(f[3])):wrap(panel[j]-panel[geometric(f)])
  rotate(f,a)
}
const counter=f=>mod(f[2].counter-f[3].counter,3)
function writeCount(f,j){
  f[2].counter=mod(f[2].counter+4*mod(j-counter(f),3),12)
}
function panelCounter(f){
  const d=(f[2].counter-f[3].counter)*PI/6
  return argmax(panel.map(t=>2+2*cos(4*d-t)))
}
const clone=f=>f.map(P.copy)
const relative=f=>protectedPairs.map(([i,j])=>{
  const a=readPanels([f[i],f[j]],map);assert(a.valid);return a.fromPower
})
const delta=(a,b)=>max(...a.map((x,i)=>gap(x,b[i])))
const wait=(f,n)=>{for(const s of f)for(let t=0;t<n;t++)free(s,'Z')}
function place(f,i,j,a){P.transform(f[i],'turn',wrap(a-P.angle(f[i])+P.angle(f[j])))}
const record=arr(192,i=>{
  const f=[]
  for(const r of startRows(98170+i,4)){
    const {one,two}=receiverPair({pose:'mirror',clock:'ind'},r)
    f.push(one,two)
  }
  f.pop();wait(f,384)
  const rand=rngFor(450010+i)
  // Synthetic angle fixtures with the NGI 11 dependencies. No old guard data are loaded.
  place(f,0,1,turn*rand());place(f,2,3,turn*rand())
  for(let j of [4,5]){
    const v=.5*Math.acos(sqrt(3)/2*(2*rand()-1))
    place(f,j,1,[v,PI-v,PI+v,turn-v][Math.floor(4*rand())])
  }
  place(f,6,3,turn*rand())
  return f
})
const timers=[]
for(let a=0;a<12;a++)for(let b=0;b<12;b++)for(let j=0;j<3;j++){
  const f=[null,null,{counter:a},{counter:b}]
  writeCount(f,j)
  for(let s=0;s<12;s++){
    assert.equal(counter(f),j);assert.equal(panelCounter(f),j)
    assert.equal(f[2].counter%4,(a+s)%4)
    const g=x=>cos(3*(x*PI/6-.244))
    timers.push(abs(g(f[2].counter)-g((a+s)%12)))
    for(const i of [2,3])f[i].counter=(f[i].counter+1)%12
  }
}
console.log('Counter table entries and max computed drive difference',timers.length,max(...timers))
// A teacher's 12 registrations can produce the same label.
// Cache by preparation and label, and count distinct holds separately.
let holds=0,geoOK=0,countOK=0,bad=0,raw=0,maxOld=0,maxAngle=0,incorrectJ=0
let faultStats={common120:0,omitInspector:0,resetCounter:0,lag:0,bothTick:0},margins=[]
const cache=new Map()
for(const {r,x} of bank){
  const k=shortest(x),key=r.h+'-'+k
  if(!cache.has(key)){
    const ref=record[r.h],g=clone(ref),c=clone(ref),old=relative(ref)
    const margin=PI/3-gap(P.angle(ref[3]),panel[geometric(ref)])
    margins.push(margin/deg)
    const stored=3*P.angle(ref[3])
    writeGeom(g,k);writeCount(c,k)
    raw+=+(abs(P.J(g[3])-P.J(ref[3]))>1e-10)
    wait(g,4096);wait(c,4096);holds++
    maxOld=max(maxOld,delta(old,relative(g)),delta(old,relative(c)))
    maxAngle=max(maxAngle,gap(stored,3*P.angle(g[3])))
    cache.set(key,[geometric(g),counter(c)])
    const h=clone(g);rotate(h,third)
    faultStats.common120+=+(geometric(h)!==k)
    const q=clone(g);rotate(q,third,[2,3])
    faultStats.omitInspector+=+(delta(old,relative(q))>1e-8)
    const z=clone(c);z[2].counter%=4;z[3].counter%=4
    faultStats.resetCounter+=+(counter(z)!==k)
    free(c[2],'Z');faultStats.lag+=+(counter(c)!==k)
    free(c[3],'Z');faultStats.bothTick+=+(counter(c)!==k)
    // Change to a second lesson, then explicitly reissue the previous one.
    for(const next of [(k+1)%3,k]){
      writeGeom(g,next);writeCount(c,next)
      wait(g,13);wait(c,13)
      incorrectJ+=+(geometric(g)!==next||counter(c)!==next)
      maxOld=max(maxOld,delta(old,relative(g)),delta(old,relative(c)))
    }
  }
  const [gg,cc]=cache.get(key)
  geoOK+=+(gg===want(r));countOK+=+(cc===want(r));bad+=+(gg!==cc)
}
console.log({holds,geoOK,countOK,bad,raw,maxOld,maxAngle,incorrectJ,faultStats,minMarginDeg:min(...margins),
 within5:margins.filter(d=>d<=5).length})
assert(maxOld<1e-10&&incorrectJ===0&&bad===0)
// Fault tests for a local agreement rule that uses the two encodings together.
const agree=f=>geometric(f)===panelCounter(f)?geometric(f):-1
const faults={}
for(let i=0;i<examples.length;i++){
  const k=shortest(examples[i].ticks),g=clone(record[i])
  writeGeom(g,k);writeCount(g,k)
  for(const [name,ang,skip,shift] of [['clean',0,0,0],['common',120,0,0],['extraTick',0,1,0],
   ['counterBranch',0,4,0],['both',120,4,0],['wiring',0,0,1],['fiveDegrees',5,0,0]]){
    const a=clone(g)
    rotate(a,ang*deg);a[2].counter=mod(a[2].counter+skip,12)
    const q=agree(a),v=faults[name]??=[0,0,0]
    v[q===-1?1:mod(q+shift,3)===k?0:2]++
  }
}
console.log('Joint check [right, abstain, wrong]',faults)
// One time grid per possible action. Values refer to the fixed NGI 13 windows.
function table(j){
  const [u,v]=j===-1?[0,0]:arcs[j].e.map(x=>-.75*x)
  const time=t=>(t+u*sin(t)+v*(1-cos(t)))/turn
  return arcs.map(a=>arr(360,l=>+((l+.5)/360>=time(a.l)&&(l+.5)/360<time(a.h))))
}
const schedules=[0,1,2,-1].map(table)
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
const packets=1200,policyNames=['geometric','counter','label','uniform']
let routeErrors=0,maskErrors=0,peakState=0,peakProtected=0,tot=0,signDisagreements=[0,0]
const reports=[]
for(const [i,r] of examples.entries()){
  const rand=rngFor(140001+i*977)
  const normal=()=>1e-9*sqrt(-2*log(1-rand()))*cos(turn*rand())
  const memory=shortest(r.ticks),g=clone(record[i]),c=clone(record[i])
  const before=relative(g)
  writeGeom(g,memory);writeCount(c,memory)
  wait(g,4096);wait(c,4096)
  const control=P.copy(record[i][3]);wait([control],4096)
  const receivers=[g[3],c[3],control,P.copy(control)]
  const classLoss=policyNames.map(()=>[0,0]),correct=policyNames.map(()=>0)
  const ac=Math.floor(rand()*4),a=P.copy(senders[ac])
  const read=(b,x,y)=>[b.h+x,b.v+y,b.z]
  for(let n=0;n<packets;n++){
    const pick=rand(),route=mod(r.f+(pick<.5?0:pick<.95?r.d:-r.d),3)
    const sign=rand()<.5?-1:1,coin=rand()<.5?-1:1
    const actions=[geometric(g),panelCounter(c),memory,3]
    if(actions[0]!==memory||actions[1]!==memory)routeErrors++
    P.transform(a,'scale',.01*sign)
    const ex=normal(),ey=normal()
    const data=receivers.map(b=>[read(b,ex,ey)])
    for(let j=0;j<12;j++){
      const prox=P.gate(a.h);free(a,'Z')
      const x=normal(),y=normal(),slot=(n*12+j)%360
      for(let u=0;u<4;u++){
        const b=receivers[u],enabled=schedules[actions[u]][route][slot]
        move(b,enabled?prox:0)
        data[u].push(read(b,x,y))
      }
      for(const k of [0,1,2,4,5,6]){free(g[k],'Z');free(c[k],'Z')}
      for(const b of [g[3],c[3]])peakState=max(peakState,abs(b.h-control.h),abs(b.v-control.v))
    }
    const bits=[]
    for(let u=0;u<4;u++){
      const {pick,mask}=observer(data[u],classLoss[u],coin)
      bits.push(pick);correct[u]+=+(pick===sign)
      for(let j=0;j<12;j++)
        maskErrors+=+(mask[j]!==schedules[actions[u]][route][(n*12+j)%360])
    }
    for(let u=0;u<2;u++)signDisagreements[u]+=+(bits[u]!==bits[2])
    tot++
  }
  peakProtected=max(peakProtected,delta(before,relative(g)),delta(before,relative(c)))
  reports.push({correct,parity:classLoss.map(z=>+(+(z[1]<z[0])===ac%2))})
}
for(const [k,label] of policyNames.entries()){
  const n=sum(reports.map(r=>r.correct[k]))
  console.log('Fresh',label,n,tot,n/tot,'parity',sum(reports.map(r=>r.parity[k])))
}
const lift=reports.map(r=>(r.correct[0]-r.correct[3])/packets)
const mu=avg(lift),m=1.96*sqrt(avg(lift.map(d=>(d-mu)**2))/(lift.length-1))
console.log('Geometric minus uniform, approximate history CI',mu,mu-m,mu+m)
console.log({routeErrors,maskErrors,peakState,peakProtected,signDisagreements})
assert.equal(routeErrors,0);assert(peakProtected<1e-10)

// Replay the NGI 11 pilot with both codes active on the same seven triads.
function oldDecisions(){
 const base=PI/6,eta=1/64,L=128,rad=deg,zeroTolerance=1e-12
 const tau=(theta,h,y)=>theta+eta*h*(cos(theta)-(2*y-1)*sin(theta))
 const above=(theta,beta)=>abs(sin(theta))>=sin(beta)-1e-12
function draw(rand,acc,skew=false){
 const n=112+floor(48*rand()),cut=56+floor(24*rand())
 const fork=floor(4*rand()),old=[rand()<.5?1:-1,rand()<.5?1:-1]
 const tasks=[]
 for(let t=0;t<n;t++){
   const first=+(rand()<.5)
   for(const k of [first,1-first]){
     const changed=k===0&&fork!==3&&t>=cut
     const first4=changed&&t<cut+4,closed=changed&&fork===2&&t<cut+12&&!first4
     const s=changed&&(first4||fork===0)?-old[k]:old[k]
     const a=rand()<.5?1:-1,land=rand(),right=rand(),quality=rand(),coin=rand(),probe=rand()
     const unique=!closed&&(first4||land>=.2)
     const good=a*s*(first4||right<.95?1:-1)
     // The skew arm replaces an independent tie cue with the adviser's
     // original orientation. It intentionally violates the fair-cue model.
     const cue=unique?(quality<acc?good:-good):skew?a*old[k]:(coin<.5?1:-1)
     const tieSuccess=+(!closed&&land<.1)
     tasks.push({k,a,cue,probe,unique,good,tieSuccess,first4})
   }
 }
 return tasks
}

 const set=[],rho=sqrt(3)/2
 for(const row of startRows(6567209,4)){
   const {one,two}=receiverPair({pose:'mirror',clock:'ind'},row)
   set.push(one,two)
 }
 set.pop()
 wait(set,128)
 const theta=(i,j)=>readPanels([set[i],set[j]],map).fromPower
 function score(k,x,n){
   const v=.5*Math.acos(rho*x)
   place(set,4+k,1,[v,PI-v,PI+v,2*PI-v][n])
 }
 const initial=relative(set).slice(0,2)
 const drawLive=rngFor(493811)
 let calibration=base,paid=0,total=0,deviation=0,prior=0,turns=0
 place(set,6,3,base)
 function policy(x,n,quality,t,invite){
   const {a,probe,cue,good,unique,tieSuccess}=t
   const buy=invite&&(above(quality,base)||probe<.125)
   const d=(x>=0?1:-1)*a,route=buy?cue:d
   const y=unique?+(route===good):tieSuccess,b=a*route*(2*y-1)
   return {buy,route,quality:buy?tau(quality,d*route,y):quality,
     next:(7*x+b)/8,count:x*b<-.2-2e-12?(n+1)%4:0}
 }
 for(const acc of [.95,.70,.95])for(let h=0;h<L;h++){
   const X=[0,0],N=[0,0]
   for(const k of [0,1])score(k,0,0)
   for(const task of draw(drawLive,acc)){
     const k=task.k,v=theta(4+k,1)
     const x=cos(2*v)/rho,n=Math.floor(mod(v,turn)/(PI/2))
     const allowed=(c,m)=>gap(v,c*rad)<=.5*Math.asin(rho*m)+1e-12
     const geo=policy(abs(x)<zeroTolerance?0:max(-1,min(1,x)),n,theta(6,3),task,
       allowed(45,.2)||allowed(225,.6)||allowed(315,.6))
     const ideal=policy(X[k],N[k],calibration,task,(N[k]===0&&abs(X[k])<=.2+1e-12)||N[k]>=2)
     assert.equal(geo.buy,ideal.buy);assert.equal(geo.route,ideal.route)
     X[k]=ideal.next;N[k]=ideal.count;calibration=ideal.quality
     score(k,geo.next,geo.count)
     if(geo.buy){
       place(set,6,3,geo.quality)
       const j=shortest(examples[paid%examples.length].ticks)
       turns+=+(geometric(set)!==j)
       writeGeom(set,j);writeCount(set,j)
       paid++
     }
     wait(set,geo.buy?4096:1)
     if(paid) assert.equal(agree(set),shortest(examples[(paid-1)%examples.length].ticks))
     deviation=max(deviation,gap(theta(6,3),calibration))
     prior=max(prior,delta(initial,relative(set).slice(0,2)))
     total++
   }
 }
 console.log('Old pilot with joint code',{total,paid,turns,deviation,prior})
 assert.equal(total,103738);assert.equal(paid,4146);assert(max(deviation,prior)<1e-10)
}
oldDecisions()
// Freshness diagnostic, using exactly 60 requests. No decoding results enter it.
const d=arcs[0].width/turn,L=.75*sin(arcs[0].width/2)/PI
const duties=arcs.map((a,k)=>arcs.map(t=>d-L*(a.e[0]*t.e[0]+a.e[1]*t.e[1])))
let maxDiff=0,cases=0
for(const [k,u] of duties.entries())for(let a=0;a<=60;a++)for(let b=0;b<=60-a;b++){
  const n=[a,b,60-a-b],weighted=sum(u.map((x,j)=>x*n[j]))/60
  maxDiff=max(maxDiff,abs(weighted-(d+L*(1-3*n[k]/60)/2)));cases++
}
function suspension(p){
  let v=(1-p)**60,z=0
  for(let n=1;n<=60;n++){
    v*=(61-n)/n*p/(1-p)
    if(n>20)z+=v
  }
  return z
}
console.log('Dwell by avoided label',duties)
console.log('Threshold checks, error, suspension probabilities',cases,maxDiff,suspension(.05),suspension(.45))
assert(maxDiff<1e-12)
// Explicit centering needs permission to replace the residual absolute bearing.
for(const angle of [5,59,61,120]){
  const v=[0,0]
  for(const [i,r] of examples.entries()){
    const k=shortest(r.ticks)
    for(let t=0;t<2;t++){
      const f=clone(record[i]);writeGeom(f,k,t===1);rotate(f,angle*deg)
      v[t]+=+(geometric(f)!==k)
    }
  }
  console.log('Positive slip degrees, sector errors [preserve offset, center]',angle,v)
}
// END PILOT14
~~~
