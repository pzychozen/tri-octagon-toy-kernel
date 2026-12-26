# NGI 15 · Which lesson should the clock use?

**Pilot and research handoff for Hilmir and Codex · 26 December 2026**

The seven-triad receiver can use contact patterns from its own spring to choose a stored lesson for the next turn. I tested this with two independently addressable route labels, an explicit three-state rule for predicting change, and no context signal to the selector. The benefit depends on the traffic. The same rule lost accuracy when the context was independent from one turn to the next.

**Recommended next step.** Replicate the hidden switch on the actual NGI 14 teaching and guard scripts. Keep the fallback that favors the shared favorite. It sets a higher bar than uniform service or repeating lesson A. Test whether the selector can recognize when prediction is unhelpful.

## 1. An experiment that makes the problem visible

A turn contains 30 requests, each carrying an independent amplitude sign for 12 ticks. Both contexts send 50% of traffic to the same favorite. The two other routes exchange their 45% and 5% shares. Stored lesson A says which route to avoid in context A. Lesson B plays the corresponding role in B. Context changes only at a turn boundary.

The two labels reveal the shared favorite by elimination in this task. This fact is known to the controller. At every boundary it can follow A, follow B or point the existing timing preference toward the common favorite. The action is fixed for all 360 ticks. I committed the uncued choices before drawing the new context. Only the comparison with a supplied cue gets the correct context directly.

In the surprise test, the hidden context had a 90% chance of repeating on each turn through turn 20. From turn 21 it switched every time. No event flag was sent.

| Turn | Follow previous vote | Undecided | Predict the opposite | Right lesson | Wrong lesson | Use favorite |
|---|---:|---:|---:|---:|---:|---:|
| 21 | 147 | 30 | 15 | 12 | 139 | 41 |
| 22 | 57 | 101 | 34 | 48 | 13 | 131 |
| 23 | 50 | 23 | 119 | 126 | 37 | 29 |
| 24 | 32 | 34 | 126 | 123 | 15 | 54 |

Each row covers 192 streams. The first three columns give the stored prediction rule before the next observations. A tied last vote also sends the clock to the favorite, so the two groups of columns can differ. On turns 25–40 the clock selected the right lesson 2,451 times, the wrong one 181 times and the favorite 440 times. All 3,072 choices are included.

Over the entire changed second half, the seven-triad selector decoded 59.951% of signs. Always favoring the common favorite gave 59.603%, repeating the last vote gave 58.115%, and the supplied cue gave 60.422%. The initial mistakes matter when a change is brief.

## 2. What the receiver observes

I checked the GitHub Lab modules against the local research copy and compared the parsed 043 geometry. The pilot uses the original isolated 042 update with gain disabled and both message accumulators clamped at zero. An added eligibility mask switches the spring. It uses the 37-site empty diameter ball rule at clearance factor 0.885, the same route order O3, O10, O0 against I1 and the same fixed-strength timing family as NGI 13.

The pulse detector reads the receiver's own position and velocity with independent Gaussian errors of standard deviation $10^{-9}$, plus exact local drive. Put $x=h-\log((1+\sqrt5)/2)$. It compares the measured residual

$$
v_{t+1}-0.8v_t-0.05z_{t+1}+0.30x_t
$$

with zero and $-0.10x_t$. The closer value votes closed or open. The sign decoder separately compares the observed trajectory with calibrated sender templates for the two counter classes. A closed packet gets a shared independent coin. Correct signs are for grading only.

The selector knows its commanded motion, calibrated window order, packet boundaries and turn origin. It gets no true route IDs, sender signs, hidden context, rewards, switch probability or future requests. The **environment** needs the actual requested address to switch the spring. That routing mechanism remains external.

### An opportunity is different from a request

On the tested time grids a packet overlaps at most one of the three windows. The appendix checks this assumption. For each route $j$ count the number $n_j$ of packets that could have contacted it. Read the first eligible tick of each such packet. If the residual says open, count a hit $h_j$. Some packets have no opportunity at all. Ignore them for selection.

For example, when avoiding O3, the opportunity counts are 2, 6 and 7. When favoring O3 they are 8, 3 and 4. Under independent requests at a fixed distribution throughout the turn and a perfect pulse detector, $h_j/n_j$ estimates that route's request share. Raw hit counts would favor routes we already give more time. A missed opportunity is informative only with a reliable spring, clock and detector.

Let $a,b$ be the material labels that lessons A and B avoid. Compare $h_a n_b$ and $h_b n_a$. The smaller side supplies the current vote. Equality gives a neutral vote. This rule has no need for numerical division or the true 50/45/5 probabilities. The differing labels and known relationship between the two worlds are task design assumptions.

## 3. Where the decision lives

| Variable | Existing receiver coordinate | Values |
|---|---|---|
| Avoided label A | $(c_6-c_3)\bmod3$ | O3, O10, O0 |
| Avoided label B | $(c_2-c_3)\bmod3$ | O3, O10, O0 |
| Last vote | Strongest of three panel powers comparing faces 3 and 1 | A, B, tie |
| Predictive tendency | $((c_4-c_1)\bmod3)-1$ | Invert, undecided, follow |

The last vote starts neutral. The tendency starts at zero. If consecutive non-tied votes agree, increase the tendency by one, capped at +1. If they differ, decrease it by one, floored at −1. A tie leaves the tendency unchanged and replaces the vote with a tie. At the next turn, a positive tendency follows the last vote, a negative one inverts it and an undecided tendency or tied vote uses the common favorite.

This is an explicit adaptive rule. The clock estimates whether recent evidence repeats or reverses. It has no language understanding or general concept of context from this task.

### State and resource accounting

The phase write applies a whole multiple of 120° to faces 2, 3 and 6 together. Each counter write adds a multiple of four modulo 12. This preserves the periodic drive in real arithmetic. A common turn of all seven faces cancels in the comparison between 3 and 1. The vote now depends on a cross-group coordinate, which is vulnerable to independent turns. Counter resets and missed updates remain risks.

Two new ternary variables occupy old coordinates. The detector also uses temporary hit counts and a fixed timing calendar. The sign decoder uses numerical template errors. No extra receiver triad was used. An ordinary numerical update checked the geometric tendency and last vote on every turn. An equivalent scalar controller can implement these decisions.

A separate encoding test exhausts all $3^4=81$ joint words from one supplied seven-face fixture. Each word receives one 4,096-update hold and a common 1.19-radian turn. From every held word I wrote each of the 81 target words and read immediately. The 6,561 rewrites are transition checks. They do not constitute 6,561 independent holds or 81 separately learned tasks. In particular, some words have identical lessons, and some combinations may never arise in ordinary use.

The delivery streams start with two distinct labels directly written into the supplied fixture. They include a common random rotation and a 4,096-tick hold. Both labels were unchanged at every monitored turn. I monitored the five old gaps, not the full local guarded-edit program. Absolute signed products can change. The local NGI 14 strict undo and operational guard fixtures require a separate test with these new writes.

## 4. Fresh sign delivery

Each row uses 192 fresh random histories of 40 turns, with 32 histories for each ordered pair of distinct route labels. Each policy sees the same requested routes, signs, noise, context and fallback coins in a history. The sender receives a fresh ±1% scale impulse at each packet and continues evolving. Each policy's receiver also runs continuously. Only the seven-triad selector needs the full set of seven evolving faces. The other policy arms use their own payload receiver and scalar controller state. They share the deterministic teacher-free sender. The graded payload is **230,400 packets per row per policy**. The 192 histories share a starting fixture, and the initial stored lessons are assigned directly. These are simulations rather than independent training runs.

| Traffic | Uniform | A only | Shared favorite | Follow last vote | Seven triads | Rate learner | Correct cue |
|---|---:|---:|---:|---:|---:|---:|---:|
| 90% repeat | 58.20% | 58.74% | 59.45% | **59.86%** | 59.66% | 59.71% | 60.28% |
| Independent fair draws | 58.38% | 58.92% | **59.67%** | 59.04% | 59.16% | 59.59% | 60.39% |
| Always alternate | 58.54% | 58.98% | 59.61% | 58.15% | **60.18%** | 60.12% | 60.50% |
| 52/36/12, 90% repeat | 58.28% | 58.89% | **59.71%** | 59.46% | 59.45% | 59.69% | 59.90% |
| Hidden change after turn 20 | 58.31% | 58.80% | 59.50% | 58.93% | **59.76%** | 59.43% | 60.30% |

Bold indicates the highest observed accuracy without the supplied cue. The cue is a comparison with extra information. It is not a theoretical upper bound on all possible timing laws.

| Seven triads minus shared favorite | Additional correct signs | Gain in percentage points | Approximate paired 95% interval |
|---|---:|---:|---:|
| 90% repeat | +476 | +0.207 | +0.113 to +0.301 |
| Independent | −1,188 | −0.516 | −0.609 to −0.422 |
| Always alternate | +1,312 | +0.569 | +0.466 to +0.673 |
| 52/36/12 | −592 | −0.257 | −0.355 to −0.158 |
| Hidden change | +592 | +0.257 | +0.166 to +0.348 |

Intervals use the history-level paired difference and 1.96 standard errors. They are descriptive. The change experiment was added after the first comparison. The pilot observed zero contact mask mismatches in these settings. This is a favorable sensor regime. The maximum old-gap error at monitored delivery checkpoints was below $4.1\times10^{-15}$ radians.

**The failure on random turns is informative.** A choice made before an independent fair draw has no predictive information about that draw. The shared favorite makes productive use of what the two labels have in common. Beating a one-lesson control alone would give an overly optimistic reading of context recognition.

### Why the shared favorite is a real competitor

For timing radius $R$, window factor $S=\sin(W/2)/\pi$, current demand probabilities $p_a,p_b,p_f$ and the common favorite $f$, continuous weighted contact under the two directional actions satisfies

$$
J(\text{avoid }a)-J(\text{favor }f)
=\frac{RS}{2}(3p_b-1).
$$

This follows by taking dot products of the three unit vectors 120° apart. Choosing lesson A over favoring the common route helps contact only when the other secondary route has predicted share above one third. In the 50/45/5 worlds, if $q$ is the forecast probability of context A, then $p_b=0.05+0.40q$. This gives the boundary

$$
q>\frac{17}{24}\approx70.83\%.
$$

In the reflected case choose B when $q<7/24$. Between the two cutoffs, favoring the common route is best among these three actions for expected continuous contact. For 52/36/12, the analogous threshold for A rises to $8/9$. These thresholds concern contact. Finite packets, detector noise and the cost of repositioning can change a decoding optimum.

The rate learner in the table uses two running sums starting at −1/3. For a non-tied previous vote, it adds each relevant route's new estimated hit rate minus one third to the corresponding follow or reverse score. On the next decision it picks the larger positive score or falls back to the favorite. It uses two numerical scores and a stored previous vote. This learner reduces the loss on random turns but accumulates stale evidence after a regime change. The seven-triad tendency is bounded, reacts more quickly here, and pays for that speed on random turns.

## 5. Separate geometric result · the full midpoint test cannot pass

The supplied comparison reports zero successes on 959,040 sampled axes and poses. The following argument covers every relative rotation and every positive inner scale smaller than the outer scale for the stated concentric welded shells.

For distinct sites $a,b$, projection onto the midpoint of the chosen axis is equivalent to lying in the plane

$$
H=\{p:(p-(a+b)/2)\cdot(b-a)=0\}.
$$

Each shell is the union of the vertices of three planar regular octagons. A plane distinct from each panel plane intersects each panel plane in at most a line. A line meets the panel's circumcircle at most twice. Consequently that plane contains at most six shell vertices. A panel plane itself contains eight shell vertices. Its intersections with the other two panels are the welded edges and add no vertices.

The three outer panel planes are all at the same positive distance from the center. The inner panel planes are closer by the inner scale factor. Therefore a plane can coincide with a panel plane on at most one shell.

- If $H$ contains the center, it contains at most $6+6+1=13$ marked sites.
- If it misses the center, it contains at most $8+6=14$ marked sites.

The two chosen endpoints do not belong to their own bisector plane. The proposed full-set construction needs the other **35** sites in that plane. The upper bound of **14** excludes it. This is a conservative upper bound, not a claim that 14 is attainable. The argument concerns exact midpoint equality. It leaves smaller subsets and other projection criteria open. It gives no physical identification with the Bars paper.

The appendix checks the source mesh for the panel incidence, shared radius and plane offsets used here. The plane argument is mathematical reasoning, with no new Lean certificate.

## 6. Next work for Codex

1. **Replicate on the original seven faces.** Receive both lessons through the original orientation and teaching bursts. Start from the original protected-memory fixtures. Audit the new $c_4-c_1$ write and the outer group turn for interference with every old observer, counters, signs, margins, inspectors, proactive votes and strict undo. The new trits cannot also serve as the old independent check without a resource trade.
2. **Hide the selector inputs at the interface.** Give it only local spring measurements, registered windows, calibration and its own state. Keep actual addresses in the environment. Commit the action before drawing the next hidden state. Vary the turn of the switch without disclosure. Repeat with no switch, independent worlds, equal lessons, different favorites and unequal route noise.
3. **Test when to decline prediction.** Compare the bounded tendency with a scalar implementation of the same rule, the common favorite, always following, always reversing, decaying hit-rate estimates and a supplied cue. Include true sign outcomes only in the grader. Test whether a confidence rule beats the shared favorite on informative streams and limits harm on unpredictable ones. Report matched uncertainty by history and the first few turns after each switch.
4. **Measure what the spring hides.** Introduce missed pulses, phase drift, counter lag, bursty traffic and route-specific loss. A miss may mean low demand or a broken sensor. Try equalizing the contact records in two worlds requiring different actions. Preserve the impossibility case if local evidence cannot distinguish them.
5. **Count costs and keep isolation.** Report excess correct signs and correct signs per total update including teaching, storage, waiting and any paid probes. Keep earlier studies, native kernel, Lab, accepted reference and GitHub unchanged for this experiment.

## Reproduction

I read the supplied NGI 14 report, comparison and Nine.html. I compared the local Lab sources with the [GitHub research modules](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/main/notebook/TriOcta_Lab/web) and the [043 mesh](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/main/notebook/043_Monster_Cube/geometry.json). The seven JavaScript blob IDs matched and the parsed geometry agreed. The archive rows printed first are extracted from the viewer. All rows after that are fresh tests. The original local NGI 14 generator and full guarded-trial data were outside this replay.

I ran Node 24.24.0 with the [previously pinned checkout](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/9ef7dec6ea3b7a8d7e7f3f67ddd6896697bf69ae). The SHA-256 of Nine.html is b6d8370091330583614903e8b0a41678be1b6e53cdae7e8052431b608db580bc. The pilot reads the viewer's state and counts as JSON. It does not execute the viewer scripts. Save NGI_15.md in a new study directory beside the local toy repository and NGI 14 folder.

~~~cmd
python -c "from pathlib import Path; s=Path('NGI_15.md').read_text(encoding='utf-8'); Path('pilot15.mjs').write_text(s.split('// BEGIN '+'PILOT15')[1].split('// END '+'PILOT15')[0],encoding='utf-8')"
node pilot15.mjs ..\.. ..\NGI_14_20261226\Nine.html
~~~

Use an optional final argument of 6 for a smoke test. The default is 192 histories per regime. The log calls the seven-triad arm trit and the always-follow arm persist. The three numbers after each accuracy count turns selecting the right lesson, the wrong one and neither. Tiny numerical residuals can vary by runtime.

### Runnable appendix

~~~js
// BEGIN PILOT15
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
// END PILOT15
~~~
