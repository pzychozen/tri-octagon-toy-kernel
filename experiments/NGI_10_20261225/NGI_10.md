# NGI 10 · How long should the clock doubt its adviser?

**For Hilmir and Codex · Research handoff and reproducible pilots · 25 December 2026**

**Start here, Codex.** Test whether the two additional opinion triads can retain a short history of contradictions alongside their existing scores. Then ask whether Ryuki can respond to a temporary problem without erasing a useful opinion. Keep the research local, preserve the original six-triad experiment and keep the NGI 08 guard in charge of writes.

I found a sharp four-event limit in the decision rule visible in NGI 09. The same angular coordinate can encode the score and the history needed to recognize the fourth event. It costs angular precision. The evidence below suggests testing when to inspect first. Automatic reversals did poorly when a change was brief.

## What happened in history 2

These values come from the supplied Six_openings.html. Probabilities in the middle column refer to the route actually chosen. The last column refers to following A next time.

| A visit | Chosen route | Forecast | Arrival | Surprise | Next estimate for A |
|---|---|---:|---|---|---:|
| 44 | Follow A | 86.64% | Late | Yes | 75.81% |
| 45 | Go against A | 24.19% | On time | Yes | 66.33% |
| 46 | Follow A | 66.33% | Late | Yes | 58.04% |
| 47 | Go against A | 41.96% | On time | No | 50.79% |
| 48 | Go against A | 49.21% | On time | No | 44.44% |

At visit 45 a **success** counted against A. It was the outcome of acting on the opposite recommendation. The learner has access to one road's arrival bit. In a world where both roads can work or both can fail, a single observation cannot establish what would have happened on the other road.

I replayed the score recursion from zero for 128 histories of two advisers and 128 visits each. The reconstructed decisions to inspect matched all 32,768 flags using a score magnitude below 0.32 or a prior surprise. That threshold is consistent with these rows. Check the exact inequality and boundary convention in the original source. The largest difference from a displayed next score was approximately 0.0000005. The replay counted 7,072 checks, 1,444 avoidable errors and 193 errors in the first 16 post-change visits to A.

The report gives 1,573 errors for uncertainty alone, including 336 in the same immediate window. This implies **143 fewer errors there and 14 more elsewhere** under the surprise policy, for 129 fewer overall at 3,629 additional checks. With unit error cost the two fixed policies tie at a check price of about 0.03555. The comparison uses aggregate differences. The full uncertainty-only trajectories were outside the attachment.

## Why a fifth consecutive surprise is impossible under this rule

Use signed advice $a$ and chosen road $r$ in $\{-1,+1\}$. Let $Y$ be the observed arrival bit, $x$ the pre-choice signed score in $[-1,1]$ and $b=ar(2Y-1)$. The viewer is consistent with

$$
p=\frac{1+arx}{2},\qquad
|Y-p|=\frac{1-bx}{2},\qquad
x_{t+1}=\frac{7x_t+b_t}{8}.
$$

A surprise means $|Y-p|>0.60$, equivalently $bx<-0.20$. It requires a score magnitude above 0.20 and evidence with the opposite sign. After such an update the magnitude is $(7|x|-1)/8>0.05$. The score keeps its sign. Therefore all evidence bits within a run of surprises are identical, even though the choices and arrivals can alternate.

After $j$ consecutive surprises,

$$
|x_j|=(1+|x_0|)(7/8)^j-1.
$$

At $j=4$ the largest possible remaining magnitude is $353/2048=0.17236328125$, below the next threshold. Four are attainable from $x_0=1$ with four opposing bits. In general, a run of four requires $|x_0|>1.2(8/7)^3-1\approx0.791254$. This is a direct algebraic result for the indicated update and exact forecasts. A different rate, a missing update, transmission quantization or using a different score for the alarm requires a fresh argument. This finding has no Lean certification here.

### What the replay says about streaks

Each row counts the first time a particular streak reaches that length, including streaks that continue. A wrong estimate means its sign before that update opposed the adviser's hidden reliability direction. That field belongs to the grader only.

| Streak reaches | Occurrences | Wrong estimate direction | Fraction |
|---|---:|---:|---:|
| 1 | 3,985 | 193 | 4.8% |
| 2 | 664 | 145 | 21.8% |
| 3 | 148 | 83 | 56.1% |
| 4 | 34 | 33 | 97.1% |

The last row is small and selected after inspecting the data. It describes these histories. It gives neither the probability of a permanent reversal nor the success rate of flipping the score. A permanent reversal and a four-visit disturbance can give exactly the same observations through visit four. No controller using only that prefix can know which world it is in.

## One registered angle carrying two quantities

Take one extra opinion face per adviser, each measured against the existing second inner face. Read the full signed relative angle $\theta$ from the three registered panel powers. With $\rho=\sqrt3/2$ encode

$$
x=\frac{\cos(2\theta)}{\rho},\qquad
n=\left\lfloor\frac{\theta\bmod 2\pi}{\pi/2}\right\rfloor.
$$

Let $v=\tfrac12\arccos(\rho x)$. To write a score, choose the angle indexed by the previous streak count $n$ from this ordered list,

$$
(v,\ \pi-v,\ \pi+v,\ 2\pi-v).
$$

A normal observation clears the count. A surprise advances it. Recognize the fourth when $n=3$ and the next bit contradicts strongly. Then clear the count. With the ordinary update the next visit is already in the uncertainty band and a fifth surprise is impossible. If an application needs to recall that a fourth occurred later, this four-state reset loses that fact.

Each branch stays at least 15° from its quadrant boundaries. A small read error may change the score even while the quadrant is right. For angular error $\epsilon$ the absolute score error is at most $2|\sin\epsilon|/\rho$ before clipping, about 0.2013 at 5°. Actual branch decoding requires the full signed panel reading. The doubled cosine alone loses the quadrant. This code trades precision and movement for two bits of discrete state.

### Six-triad storage test

I used the pinned Research 042 modules, six settled triads and the public three-panel readout. Four base faces evolve freely, and both additional opinion faces refer to the same inner base face. Only the selected opinion face turns. This is a standalone storage test. It has direct local access, assumes ordered panels, and omits the spring relay, full NGI 08 guarded map and undo. The code does not establish safe coexistence with that complete system.

In 32 new synthetic histories with a lasting change, the two-surprise policy made 894 checks and 386 avoidable mistakes. Each of 8,192 updates was followed by 4,096 free ticks with the historical accumulators held at zero. Counts 0, 1, 2 and 3 appeared after 7,009, 989, 161 and 33 updates respectively. The geometric and numerical controls agreed on every inspection and route. Both decoded counts matched the scalar control after every hold. The maximum observed score discrepancy was below $9.4\times10^{-15}$. The unused opinion angle and the two monitored base gaps changed by less than $4\times10^{-15}$ radians over their respective comparisons.

At each decision I separately perturbed the read angle by both signs of a fixed error, then discarded the perturbation. The decision here is whether to inspect, follow or oppose. Each row contains 16,384 probes on the same clean trajectories.

| Absolute read error | Wrong quadrant | Changed decision |
|---|---:|---:|
| 0.1° | 0 | 27 |
| 1° | 0 | 289 |
| 5° | 0 | 1,629 |
| 14° | 0 | 6,192 |
| 16° | 167 | 7,246 |

The discrete history survives larger errors than the decisions in this encoding. Test persistent reference slips, noisy writes and branch transitions separately. A correctly decoded count gives no assurance about the numerical score.

## Does waiting pay?

I generated new matched route histories for these comparisons. The original road generator and its event files were absent from the two attachments. These are independent pilot results under explicit choices.

- Each bank has 512 histories, each with 128 visits per adviser. Both roads arrive with probability 0.10, neither arrives with probability 0.10 and exactly one arrives otherwise. When one works, advice is correct with probability 0.95 or 0.05, and an independent paid inspection identifies the right road with probability 0.95. On ties the inspection recommends a random road.
- A changes at a hidden visit indexed 42–71 from zero. Its reliability reverses either permanently or for only four visits. B stays fixed. A third world stays unchanged. Matched worlds share all random draws. The learner uses only its addressed state, recommendation, optional inspection and chosen outcome. A mistake means only the other road would have succeeded.
- All policies inspect when $|x|<0.32$. The one-surprise version also inspects after any surprise. The two-surprise version waits for two consecutive surprises before adding that check. Both update the score on **every** visit. The optional fourth-event reversal reconstructs the pre-streak magnitude by inverting the four updates and swaps its sign.

### Free choice of when to pay

| Policy | Lasting change, checks | Lasting change, errors | First 16 A visits after change, errors | Four-visit change, errors | Unchanged, errors |
|---|---:|---:|---:|---:|---:|
| Uncertainty alone | 12,888 | 6,360 | 1,475 | 6,331 | 5,275 |
| One surprise | 27,383 | 5,663 | 841 | 5,701 | 5,238 |
| Two surprises | 14,248 | 6,139 | 1,250 | 6,120 | 5,273 |
| Two, with half-step on third | 13,240 | 6,128 | 1,215 | 6,349 | 5,296 |
| Two, with reversal on fourth | 13,255 | 6,158 | 1,245 | 6,429 | 5,306 |
| One, with faster rate 1/4 | 24,859 | 5,713 | 783 | 6,058 | 5,346 |

The early column uses 8,192 decisions. Other columns use 131,072 each. In the lasting world, waiting for two saves 13,135 checks at the cost of 476 extra errors. The break-even price is 0.03624 errors per inspection. At the illustrative price 0.10 the two-surprise rule costs 7,563.8 versus 8,401.3 for one. If mistakes matter more, one surprise may be preferable.

One failure deserves attention. In the 12 visits immediately after a four-visit disruption ended, the two-surprise rule made 244 avoidable errors on A. Automatically reversing the stored opinion after four surprises raised that to **530** on the same 6,144 opportunities. I would keep that shortcut out of the writer.

### Equal check budgets

An exploratory second seed bank gave each policy exactly 16 checks per adviser per history. It follows its own requests until the quota is used and spends any remaining quota when remaining visits equal remaining checks. It knows the horizon. Both use 16,384 checks per world. These results depend on the scheduling rule.

| World | Errors after one | Errors after two | Two minus one per history | Paired standard error |
|---|---:|---:|---:|---:|
| Permanent change | 6,464 | 6,359 | −0.205 | 0.090 |
| Four-visit change | 6,234 | 6,229 | −0.010 | 0.092 |
| No change | 5,350 | 5,341 | −0.018 | 0.076 |

The difference in the lasting world is modest. The scheduler denied 10,729 requested checks to the one-surprise policy and 1,804 to the two-surprise policy there. It forced 71 and 4,088 checks respectively. The two other comparisons give little evidence of a difference. A fresh bank with unknown horizons and matched replenishment rates would test whether the effect comes from quota exhaustion.

## The next experiment for Ryuki

**Can she question a recommendation temporarily and return to her earlier judgment when the circumstances return?**

1. Reproduce the supplied viewer audit, verify the exact update and inequality in the NGI 09 source, then prove or falsify the four-event bound for that implementation. Keep the real-arithmetic calculation separate from the quantized forecast used on the spring. In particular, a small error can cause the first and fourth events to move across the threshold.
2. Run paired forks with identical observations for the first four visits, then branch into continued reversal, restoration and an environment failure affecting both roads. Add a no-change world. Expose neither the branch nor the switch time. Give the clocks the same inputs until an observable difference arrives. Check that they make identical decisions on identical prefixes.
3. Test a reversible provisional response. Before replacing a confident opinion, let the controller spend a check on the next relevant visit. Compare waiting, a permanent update, and a temporary change that expires without support. Include fixed and replenishing budgets, noisy inspections, unannounced task lengths, a frozen policy and a matched numerical control. Reserve another bank before tuning. Separately test whether an independent context observation helps tell a route problem from a change in advice.
4. Use the original communication path and measure its full cost. The outer observer can compute $b=ar(2Y-1)$ from advice, route and arrival. Check whether the existing feedback bit can represent this convention. The inner controller needs a way to communicate a check request. Charge that signal or demonstrate an existing representation for it. Count extra motion, reference calibration, finite precision, branch slips, context, counters and any temporary copy.
5. Recheck old guarded edits, undo, both phase gaps, margins, unaffected adviser, invitation to inspect and route separately. Report the first failure trace, cumulative checks, avoidable errors, latency and recovery after the disruption ends. Keep policies observational. Treat a numerical tie as geometric feasibility. No extra training or public release is part of this test.

## Reproduce the pilots

The two inputs supplied by Hilmir were the NGI 09 report and the interactive viewer. The experiment below reads only the viewer and the [pinned Research 042 modules](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/9ef7dec6ea3b7a8d7e7f3f67ddd6896697bf69ae/notebook/TriOcta_Lab/web) with the checkout's companion geometry JSON. I used Node 24.24.0. The pilot parses the viewer as data and makes no changes to any input. The viewer includes 192 timing rows. Its half-depth and known-reference presets both identify all 48 displayed orders each. I did not rerun the live timing grid or resolve within-turn drift.

- Report SHA-256 `9ec7ed7eb2fcae3c0590a8ebb8cef959c05bd9cd7d228d301224fe8b7b62b3ed`
- Viewer SHA-256 `21b79c0fe0f92d5a6593a5b56344dc13f2adc95b1e8443aa8f08fc8345b0563f`

Place this file in a new study folder beside the trusted checkout and NGI 09 directory. In Command Prompt run the following.

```cmd
python -c "from pathlib import Path; s=Path('NGI_10.md').read_text(encoding='utf-8'); Path('pilot10.mjs').write_text(s.split('// BEGIN '+'PILOT10')[1].split('// END '+'PILOT10')[0],encoding='utf-8')"
node pilot10.mjs ..\.. ..\NGI_09_20261225\Six_openings.html
```

In the free-budget log, avg and se compare the cost per history with the one-surprise policy, at the stated example price. In the equal-budget log they compare errors per history. The geometry log concerns a separate seed bank. A streak count of zero includes reset after the fourth event.

## Runnable appendix

```javascript
// BEGIN PILOT10
// NGI 10. Node 24.24.0. Read the NGI 09 viewer as data only.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
const root=resolve(process.argv[2],'notebook')
const lab=n=>import(pathToFileURL(resolve(root,'TriOcta_Lab/web',n+'.js')).href)
const {portalPhysics:P}=await lab('portal-math')
const {free}=await lab('portal-gate-math')
const {receiverPair,startRows,rngFor}=await lab('portal-mirror')
const {panelMap,readPanels}=await lab('portal-panel')
const {frame}=await lab('cube-math')
const geo=JSON.parse(readFileSync(resolve(root,'043_Monster_Cube/geometry.json')))
const map=panelMap(frame({vertices:geo.shell,faces:geo.faces}))
const {PI,atan2,sin,cos,acos,min,max,abs,sqrt,sign,floor}=Math
const wrap=t=>atan2(sin(t),cos(t)),clip=x=>min(1,max(-1,x))
const {traces,turns}=JSON.parse(readFileSync(process.argv[3],'utf8').match(/^const data=(.*)$/m)[1])
const blank=()=>({n:0,ask:0,bad:0})
const count=(z,ask,bad)=>{z.n++;z.ask+=+ask;z.bad+=+bad}
const viewer=blank(),early=blank(),surprises=[0,0,0,0],wrong=[0,0,0,0]
let modelGap=0
for(const h of traces)for(const k of ['A','B']){
 let n=0,state=0,prev=false
 for(const [i,[x,a,r,c,y,p,e,z,u,bad,rate]] of h[k].entries()){
   // x and p in the viewer are rounded. Use exact binary outcomes for recursion.
   assert(abs(state-x)<1e-6)
   const b=r*a*(2*y-1),big=state*b<-.2
   assert.equal(+(abs(state)<.32||prev),c)
   assert.equal(+prev,z)
   assert.equal(big,abs(e)>.6)
   assert(abs(p-(1+state*a*r)/2)<1e-6&&abs(y-p-e)<1.1e-6)
   n=big?n+1:0
   if(n){
     assert(n<=4)
     surprises[n-1]++
     if((rate-.5)*state<0)wrong[n-1]++
   }
   state=(7*state+b)/8
   modelGap=max(modelGap,abs(state-u))
   assert(abs(state-u)<1e-6)
   prev=big
   count(viewer,c,bad)
   if(k==='A'&&i>=h.cut&&i<h.cut+16)count(early,c,bad)
 }
}
console.log('viewer',{viewer,early,surprises,wrong,modelGap})
for(const j of [43,44,45,46,47])console.log('A',j+1,traces[1].A[j])
for(const mode of ['plain','equal','half','reference']){
 const b=turns.filter(t=>t.name===mode)
 console.log(mode,b.length,b.filter(t=>t.guess===t.start&&t.spin===t.direction).length)
}
// Only feedback affecting the estimate is the choice-aligned outcome bit.
// All policies use the same public adviser address.
const policies=['one','uncertain','two','mid3','reflect4','fast']
const wants=(m,x,n)=>abs(x)<.32||((m==='one'||m==='fast')&&n>0)||(['two','mid3','reflect4'].includes(m)&&n>=2)
function update(m,x,n,b){
 const j=x*b<-.2?n+1:0
 let u=m==='fast'?(3*x+b)/4:(7*x+b)/8
 if(m==='mid3'&&j===3)u=(x+b)/2
 if(m==='reflect4'&&j===4)u=-sign(x)*clip((1+abs(u))*(8/7)**4-1)
 // After four ordinary surprises the magnitude is <.2, so a check is due
 // anyway and the next outcome cannot extend this run.
 return [clip(u),j%4,j]
}
// New synthetic route bank. A: no reversal, lasting, or exactly four visits.
// Advice is correct with probability .95 or .05 when exactly one road works.
// Predraw all randomness so the policy cannot change the future trial sequence.
function world(seed,N){
 const rand=rngFor(seed)
 return Array.from({length:N},(_,h)=>{
  const cut=42+floor(30*rand())
  const prior=[h%2 ? .95 : .05,h%4<2 ? .05 : .95]
  const samples=Array.from({length:128},()=>[0,1].map(()=>
    [rand()<.5?1:-1,rand(),rand(),rand()]))
  return {cut,prior,samples}
 })
}
function scene(h,t,k,m){
 const [a,u,v,w]=h.samples[t][k]
 const changed=k===0&&t>=h.cut&&(m==='long'||(m==='brief'&&t<h.cut+4))
 const rate=changed?1-h.prior[k]:h.prior[k]
 const right=v<rate?a:-a
 const inspected=u<.2?(w<.5?1:-1):(w<.95?right:-right)
 return {a,inspected,grade:r=>({bad:u>=.2&&r!==right,y:+(u<.1||(u>=.2&&right===r))})}
}
function visit(m,pair,task,quota=null,left=null){
 const [x,n]=pair,preferred=wants(m,x,n),a=task.a
 const ask=quota===null?preferred:quota===left||(quota>0&&preferred)
 const r=ask?task.inspected:(x>=0?1:-1)*a
 const {bad,y}=task.grade(r)
 const b=a*r*(2*y-1)
 const [u,j,z]=update(m,x,n,b)
 return {r,ask,bad,b,u,j,z}
}
const cost=q=>q.bad+.10*q.ask
const bank=world(9132247,512)
for(const regime of ['long','same','brief']){
 const rows={}
 for(const m of policies){
  const all=blank(),a16=blank(),tail=blank(),per=[]
  let reacted=0
  for(const h of bank){
   const s=[[0,0],[0,0]],one=blank()
   for(let t=0;t<128;t++)for(let k=0;k<2;k++){
    const {u,j,z,bad,ask}=visit(m,s[k],scene(h,t,k,regime));s[k]=[u,j]
    reacted+=+(z===4)
    count(all,ask,bad);count(one,ask,bad)
    if(k===0&&t>=h.cut&&t<h.cut+16)count(a16,ask,bad)
    if(k===0&&t>=h.cut+4&&t<h.cut+16)count(tail,ask,bad)
   }
   per.push(cost(one))
  }
  rows[m]=per
  const d=per.map((c,i)=>c-rows.one[i])
  const avg=d.reduce((a,b)=>a+b,0)/d.length
  const se=sqrt(d.reduce((s,x)=>s+(x-avg)**2,0)/(d.length*(d.length-1)))
  console.log(regime,m,JSON.stringify({all,a16,tail,reacted,cost:cost(all),avg,se}))
 }
}
// Exploratory comparison on a separate seed bank. Both programs know
// exactly how many visits remain, with no access to the switch time.
const matched=world(7153113,512)
for(const regime of ['long','brief','same']){
 const ref=[]
 for(const m of ['one','two']){
  const out=blank(),a16=blank(),per=[]
  let forced=0,blocked=0
  for(const h of matched){
   let errors=0
   for(let k=0;k<2;k++){
    let state=[0,0],quota=16
    for(let t=0;t<128;t++){
      const {u,j,bad,ask}=visit(m,state,scene(h,t,k,regime),quota,128-t)
      const preferred=wants(m,...state)
      forced+=+(ask&&!preferred);blocked+=+(preferred&&!ask)
      quota-=+ask
      count(out,ask,bad);errors+=+bad
      if(k===0&&t>=h.cut&&t<h.cut+16)count(a16,ask,bad)
      state=[u,j]
    }
    assert.equal(quota,0)
   }
   if(m==='one')ref.push(errors)
   per.push(errors-ref[per.length])
  }
  const avg=per.reduce((s,x)=>s+x,0)/per.length
  const se=sqrt(per.reduce((s,x)=>s+(x-avg)**2,0)/(per.length*(per.length-1)))
  console.log('equal budget',regime,m,JSON.stringify({out,a16,forced,blocked,avg,se}))
 }
}
// Clock readout and storage. Four base faces plus two opinion faces.
// The seed module is unchanged. Each extra face refers to inner face 1.
const rho=sqrt(3)/2
function code(x,n){
 const v=.5*acos(clip(rho*x))
 return [v,PI-v,PI+v,2*PI-v][n]
}
function decode(t){
 const sector=floor(((t%(2*PI)+2*PI)%(2*PI))/(PI/2))
 return [clip(cos(2*t)/rho),sector]
}
function angle(a,b){
 const obs=readPanels([a,b],map)
 assert(obs.valid)
 const [A,B,C]=obs.powers
 return atan2(sqrt(3)*(B-C),2*A-B-C)
}
const slips=[.1,1,5,14,16].map(deg=>({deg,n:0,quad:0,change:0,maxDiff:0}))
function probe(phi){
 const [x,n]=decode(phi)
 const decide=(y,j)=>wants('two',y,j)?0:sign(y)
 for(const s of slips)for(const dir of [-1,1]){
    const [z,k]=decode(phi+dir*s.deg*PI/180)
    s.n++;s.quad+=+(n!==k)
    s.change+=+(decide(x,n)!==decide(z,k))
    s.maxDiff=max(s.maxDiff,abs(z-x))
 }
}
const initial=startRows(810711,3*32)
const testWorld=world(33513445,32)
let maxX=0,maxBase=0,maxOther=0,streakErrors=0,actionErrors=0,holds=0
const occupied=[0,0,0,0],motion=blank()
for(const [i,h] of testWorld.entries()){
 const faces=[]
 for(let l=0;l<3;l++){
  const {one,two}=receiverPair({pose:'mirror',clock:'ind'},initial[3*i+l])
  faces.push(one,two)
 }
 function wait(n){for(const f of faces){for(let t=0;t<n;t++)free(f,'Z');assert.equal(f.m,0)}}
 wait(128)
 const base=()=>[angle(faces[0],faces[1]),angle(faces[2],faces[3])]
 const ref=base(),bearing=k=>angle(faces[4+k],faces[1]),read=k=>decode(bearing(k))
 const set=(k,x,n)=>P.transform(faces[4+k],'turn',wrap(code(x,n)-bearing(k)))
 const number=[[0,0],[0,0]]
 set(0,0,0);set(1,0,0)
 for(let t=0;t<128;t++)for(let k=0;k<2;k++){
   const env=scene(h,t,k,'long'),old=bearing(1-k)
   probe(bearing(k))
   const a=visit('two',read(k),env),b=visit('two',number[k],env)
   actionErrors+=+(a.ask!==b.ask||a.r!==b.r)
   count(motion,a.ask,a.bad)
   set(k,a.u,a.j)
   number[k]=[b.u,b.j];occupied[a.j]++
   wait(4096);holds++
   maxOther=max(maxOther,abs(wrap(bearing(1-k)-old)))
   base().forEach((x,l)=>maxBase=max(maxBase,abs(wrap(x-ref[l]))))
   for(const l of [0,1]){
     const [x,n]=read(l)
     maxX=max(maxX,abs(x-number[l][0]))
     streakErrors+=+(n!==number[l][1])
   }
 }
}
console.log('slips',JSON.stringify(slips))
console.log('geometry',{holds,occupied,motion,streakErrors,actionErrors,maxX,maxOther,maxBase})
assert(!streakErrors&&!actionErrors&&maxX<1e-8&&maxOther<1e-8&&maxBase<1e-8)
// END PILOT10
```
