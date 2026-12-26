# NGI 06 · Change one answer and keep the strength of another

**For Hilmir and Codex · 25 December 2026 · Standalone experiment after NGI 05**

## Start here

Codex, please reproduce the selective edit below, then test whether the inner Tri-Octagon can protect earlier decisions **after the earlier cues have been withdrawn**. Keep the outer clock serving its accepted responses while the inner clock tries a change. Use the original three panels. Count every additional number the system retains. Give Hilmir one concrete before-and-after example, the first failure, and a recommendation on whether the second clock earned its place.

**My recommendation** is to test remembered constraints before scaling to language. The clean two-response edit has a direct solution on one clock. The interesting job for the inner clock is preserving information about what a later change must respect.

This is one new handoff. It includes a runnable reference experiment below and assumes you still have your own NGI 05 directory. No previous archive needs to be unpacked into the toy repository.

### Where we are

- The [pinned theorem index](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/ae556959c07ff81e270075ddc12dde0c3df1e9b1/lean/THEOREMS.md) lists 5,190 public named theorems across 639 modules. The [register](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/ae556959c07ff81e270075ddc12dde0c3df1e9b1/lean/FRONTIERS.md) lists 228 exact, 3 partial and 5 pending claims. The [branch result](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/ae556959c07ff81e270075ddc12dde0c3df1e9b1/lean/CORRIDOR.md) covers local attraction modulo common rotation on the positive interval through 0.005. The new edit described here has no Lean certificate.
- The [historical contrast](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/ae556959c07ff81e270075ddc12dde0c3df1e9b1/lean/HISTORY_TESTS.md) shows why within-triad statistics alone can miss phase. Our reader uses a cross term between two faces with a registered reference. A common turn of both faces leaves it invariant. The [042 panel code](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/ae556959c07ff81e270075ddc12dde0c3df1e9b1/notebook/TriOcta_Lab/web/portal-panel.js) supplies its power measurements.
- I reran the NGI 05 continuous experiment in Node 24.24.0. Both audits passed and all five regenerated result files matched the supplied bytes. The unguarded interval retained both earlier signs in 1,024/1,024 episodes and reached all four signs in 512. The 5° guard retained the old pair in 1,024 and reached all four in 456. The largest movement of an old normalized gain was about 0.8555 and 0.7723 respectively. The interval width is persistent state.
- The earlier sign-only shortcut at 120° gives three projections with sum zero. Reflecting the first maps (a,b,c) to (−a,−c,−b). The third sign warns if the second sign will change. If needed, reflecting the second next gives (b,c,a). This can preserve decisions away from zero while changing their strengths. In the previous sign-only pilot, 128 streams of 64 requests yielded 8,192/8,192 successful local edits using either rehearsal or the third sign. Ordinary correction gave 5,449/8,192. The new streams below use a different seed and the stronger gain criterion.

## What counts as success

For two specified unit inputs X and Y, request one reversal, for example

\[
(g_X,g_Y)\longmapsto(-g_X,g_Y).
\]

Both signed **normalized** gains must meet absolute tolerance 10⁻⁹. We also log raw real responses, actual decisions and drift. The cue to revise is supplied. Finding which association deserves revision is a separate problem.

The model has two independent 042 receiver pairs, four triads and twelve complex channels in the two-clock arm. Each face runs the existing free Z update. All four explicit accumulators stay zero. The software gives access to measured panel responses, an orientation actuator on one face and a persistent directional input map. No physical gate dynamics transport these numbers in this test. The nested shell radii and cube contact law are unchanged. There are no saved simulation branches inside a stream.

### A worked example

After two positive lessons on the 120° pair, the interval midpoint lies on the bisector. Both gains are 0.5. Keep Y at 0.5 and change X to −0.5. The solution below reduces the effective separation to 60° and turns the stored relative bearing by a quarter turn. The required bearing change depends on the starting state in general. This example shows how the arrangement can change an answer without weakening the other one.

## What to reproduce

| Numerical test | Result |
|---|---|
| Learn X and Y from the NGI 05 designs, choose one to reverse, then wait 4,096 ticks | 512/512 edits retained both requested gains |
| Same 512 edits, ordinary turn only or turn to protect Y alone | 0/512 met both gain targets in either control |
| 128 fresh starts × 64 successive requests, two live clocks | 8,192/8,192, maximum protected gain error 1.86 × 10⁻¹⁴ or less |
| Direct one-clock formula on the same requests | 8,192/8,192, also passed when delayed to match rehearsal |
| Uniform independent ±1° final turn error per edit | 8,117/8,192 local sign pairs, 0/8,192 at strict gain tolerance |
| Unrelated random direction queried once per clean edit | 4,068/8,192 signs changed, all 8,192 gains moved by at least 10⁻⁹ |

The 512 edited cases are 64 preparations × 4 first-pair assignments × 2 choices of edit. Each uses the original first two lessons, a 4,096-tick hold, an explicit overwrite, and another 4,096 ticks. The old width is retired at overwrite. Continuing to reuse that width as if its old constraints were current would be wrong. The 8,192-edit test instead starts from the gains the clocks already have. It includes 16 free ticks between requests and 4,096 final free ticks. Every clean search stream tracked the intended sequence and final gains. Signed gains encode the response for nonzero inputs away from the abstention threshold. This does not guarantee robustness for arbitrarily small inputs.

**Timing matters.** Search spent 192,512 trial ticks in total, 46 for the stretch and 1 for the return in these streams. Raw real response matched both targets on 8,064/8,192 comparisons measured from before the wait. The worst discrepancy was 7.14 × 10⁻⁸. Measuring just across the write reduced it to 6.18 × 10⁻¹⁴ or less. A direct edit with the same waits reproduced the raw shortfall. Normalized gain stayed protected. With ±1° write error the 95th percentile absolute protected-gain error was about 0.0141 and only 114 of 128 streams preserved the intended signs at every 16-tick check.

## Why the spin and stretch work

Let C be the balanced sum on the first face times the conjugate of the second. The three powers give the complex response R from the 05 receiver. For unit cue u and real input map T,

\[
d_T(u)=Tu/\|Tu\|,\qquad R(u)=C\overline{d_T(u)},\qquad g(u)=\operatorname{Re}R(u)/|R(u)|.
\]

A positive uniform scale cancels. Use the unit bisector p of X and Y, parallel to the third panel axis up to sign. Define

\[
T_q=\frac{I+(q-1)pp^\top}{\sqrt q}.
\]

The principal factors are √q and 1/√q. The determinant is one. For angle α between the original cues the effective angle D obeys tan(D/2) = tan(α/2)/q. In the original 120° layout, **q = 1 gives 120° and q = 3 gives 60°**. The physical panels stay put. This is directional resizing in the receiver. Neither value is the inner-shell scale 0.78 or 0.84.

Let u denote the edited line and v the protected one. Write φ = arg R(u), ψ = arg R(v). Seek a reversed real projection at u and the same real projection at v. One sufficient choice is

\[
\phi'=\pi-\phi,\qquad \psi'=-\psi\pmod {2\pi}.
\]

The two angular separations must then be supplementary, preserving cyclic order. For a new map T′ the required first-face turn is

\[
\Delta = \pi-2\phi+\arg d_{T'}(u)-\arg d_T(u).
\]

Substitution gives the requested real gains. On the original pair, successive edits alternate q between 1 and 3. For the direct formula the old cosine is d and the original cosine is c. Then q′ = √[(1−d)(1−c)/((1+d)(1+c))]. Distinct nonparallel cues and nonzero cross signal are required. The sum-axis choice and update rule are designed. The special two-setting map could be encoded by a bit. The numerical implementation stores a real map explicitly.

**What the inner clock computes.** It starts at an independent phase, tries a q in [1,4], turns its first face until its edited response has phase π−φ, then measures the signed phase discrepancy on the protected cue against −ψ. Bisection uses this discrepancy to select q. The outer clock continues in free motion and computes its own turn from the returned q and its present panel readings. The controller receives the two analog phases and cue directions. An external right/wrong bit alone does not provide this trial comparison. The one-clock calculation obtains the same clean result more cheaply.

## The four-response test that matters for NGI

Regenerate all 512 originally feasible four-lesson histories with the unguarded NGI 05 rule. For each, separately request reversal of X or Y. Preserve the other member's signed gain and both later signs. Wait 4,096 updates. These are **1,024 new edit requests**, separate from the 1,024 initial teaching episodes in NGI 05. The evaluator alone checks feasibility using the open-semicircle test.

| Outcome | Two-cue change alone | With later directions presented again |
|---|---:|---:|
| Feasible requests | 512 | 512 |
| All four requested signs plus both specified gains | 336 | 512 |
| Requests refused | 0 | 512 |
| Refusals that left all original gains unchanged within tolerance | — | 512 |
| All four requested analog gains met | 0 | 0 |

Two-cue editing alone displaced at least one later sign in 688 cases. Of those, 176 could have been avoided. With access to the later directions all 176 were recovered. No exact all-four gain preservation appeared. The zero count for all four gains is an empirical result for this rule. The later two response strengths remain uncontrolled.

### The hidden cost of recovering 176

The added rule can ask the outer clock how it currently answers X′ and Y′. The controller must be given those directions again. It can change the relative lengths of the two transformed basis vectors without moving either normalized basis direction. Let U have columns X, Y. After the primary edit choose

\[
T_{q,r}=T_q U\operatorname{diag}(\sqrt r,1/\sqrt r)U^{-1},\qquad r>0.
\]

The two mapped primary lines have equal length before this adjustment. For any replayed direction w = xX + yY, old sign h and desired primary gains a′ and b′, preservation is equivalent to

\[
h(x r a' + y b')>0.
\]

Intersect the positive intervals from both probes. Keep r = 1 if allowed. Otherwise use a geometric midpoint for two positive finite limits, half the upper bound or twice the lower bound for one-sided limits. Decline an empty interval. Verify both signs and both primary gains on the inner clock before committing. The positive scaling freedom also explains why this can work. Any separating linear functional with the two required primary signs has a positive relative magnitude ratio on those lines. The sign test can match that ratio without changing the two normalized primary gains.

The map stores an additional real ratio. At the four-cue checkpoint the weakest retained absolute gain was 0.00013836. The chosen maps had a 95th percentile singular-value ratio of 21.76 and a maximum of 4,171.71. Only 336 accepted maps had a ratio at most 3, and 448 at most 9. These describe the maps chosen by this rule. The best achievable aspect under these constraints remains open. Access to old cues, control precision, and large distortion are serious costs. Every fixed reader still has a homogeneous planar sign boundary because the normal is TᵀC. No additional four-sign capacity follows from this construction.

## Next work order · Can the inner clock remember what to protect?

1. **Reproduce and try to falsify the result.** Use the script below and independently implement the two-line calculation. Check both orderings, common rotations, a cue just above the abstention limit and near-parallel cues. Compare sign, normalized gain, raw real response, all powers and elapsed ticks separately. Verify that no test labels or future queries enter the learner. Preserve the first failed trace.
2. **Remove privileged replay.** Start with the same two known editable axes. During learning, let the inner pair represent only the angular interval that keeps later directions correct, using measured corrective feedback, its relative face bearing and a counted half-width. Keep the old interval for the editable pair separate. An interval for all four together can discard a constraint that becomes decisive when one old lesson is revoked. At edit time withdraw X′ and Y′, their labels, teacher history, and all snapshots. The selector may identify X or Y. Explicitly say how the receiver detects the transition from the first lessons to the protected set. Compare a supplied transition flag with one inferred from the input geometry. Ask whether the candidate normal lies in the inner interval. If the inner phase is carrying that interval, do not quietly overwrite it to rehearse the candidate. Use the analytic edit as the cheap control. Name every additional persistent variable and any transient reference.
3. **Bound the distortions first.** Try singular-value ratios ≤3 and ≤9 and a separate 5° robustness condition. Intersect the admissible ratio interval with the permitted aspect range before choosing a value. Compare a one-clock analytic edit, a sign-only check, the 05 interval, two live clocks, a shuffled inner signal, a blocked return, and explicit storage with comparable precision. Include the unrestricted replay rule as a privileged reference. Score refusals separately. Keep 512 geometrically infeasible requests visible.
4. **Decide whether to continue.** Use the same 64 designs, then fresh rotations and unknown pair gaps with the rule frozen. Test noisy inputs, noisy corrections, and 4,096 free updates. For the next milestone, require a reproducible benefit on feasible edits over the matched one-clock rule without new harm to the protected pair, at a declared storage and time budget. If gains vanish when replay is removed, identify the missing information. A clear negative result is useful. If it works, try a second revision without losing the previous protection before scaling to larger populations.

Stay in a standalone research directory. Keep native TORMENT, the accepted reference, saved runs, heartbeat, the quantum app, Builder identity, Nornweave, English training and production Ryuki out of this experiment. This phase tests a candidate operation for standalone NGI. No app release or new Lean campaign is needed to answer it.

## Run the included reference

Requires Node 24.24.0, the existing NGI 05 continuous folder and a trusted toy checkout. Lab dependencies and geometry matched the [05 snapshot](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/fe00eb9935ff9995c86b73e4d09910d87ce40cc9) and [reviewed main](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/ae556959c07ff81e270075ddc12dde0c3df1e9b1) after line-ending normalization and edge whitespace trimming. The supplied NGI 05 archive's SHA-256 was `254b6a659ea85a4c644926a6c16321b6c7a92c12692b3ad4820ce7737640df6c`. Node built-ins only. In a fresh directory next to those two sibling folders, save this Markdown and run the following in Command Prompt. Adjust the two paths as needed.

```cmd
python -c "from pathlib import Path; s=Path('NGI_06.md').read_text(encoding='utf-8'); Path('ngi06.mjs').write_text(s.split('// BEGIN '+'NGI06')[1].split('// END '+'NGI06')[0],encoding='utf-8')"
node ngi06.mjs ..\.. ..\NGI_05_20261225 > outcomes.jsonl
```

The script prints 12 JSON rows. Stream fields count local changes against the actual pre-edit state. The separate perfect field checks every 16-tick read against the cumulative intended sequence plus a final hold. The hold field applies only to the 512-case learned-pair tests. The last two rows report the four-response experiments. Extra diagnostics include the largest raw error immediately across the write and from the start of rehearsal.

```javascript
// BEGIN NGI06
// Run with Node 24.24.0. See the work order for the two directory arguments.
// All clocks use continuous/receiver.mjs from Hilmir's NGI 05. No source writes.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
assert(process.argv[2]&&process.argv[3],"Supply the checkout, then NGI_05_20261225")
const base=resolve(process.argv[3],'continuous')
const load=p=>import(pathToFileURL(resolve(p)).href)
const {make,observe,present,advance,rngFor,startRows,scale,rotate,input,degree}=await load(resolve(base,'receiver.mjs'))
const {portalPhysics:P}=await load(resolve(process.argv[2],'notebook/TriOcta_Lab/web/portal-math.js'))
const {bank}=JSON.parse(readFileSync(resolve(base,'results/design.json'),'utf8'))
const dot=([a,b],[x,y])=>a*x+b*y
const mag=x=>Math.hypot(...x), unit=x=>scale(x,1/mag(x))
const add=([a,b],[x,y])=>[a+x,b+y]
const det=([a,b],[x,y])=>a*y-b*x
const angle=x=>Math.atan2(x[1],x[0])
const wrap=x=>Math.atan2(Math.sin(x),Math.cos(x))
const turn=(s,t)=>P.transform(s.pair[0],'turn',wrap(t))
const read=(s,v)=>observe(s,v)
const phase=(s,v)=>{const {r,i}=read(s,v);assert(Math.hypot(r,i)>1e-9);return Math.atan2(i,r)}
function basis(lines,q){
  const p=unit(add(...lines))
  return [[1,0],[0,1]].map(x=>scale(add(x,scale(p,(q-1)*dot(x,p))),1/Math.sqrt(q)))
}
const image=(T,[x,y])=>unit(add(scale(T[0],x),scale(T[1],y)))
// Independent inner trial. Only the two unit cue directions and the measured
// outer relative phases are available. No labels, phase-state copy or reset.
// Each trial makes the inner response to u equal to -conj(outer response)
// after normalization. Seek conjugation on the other cue via the phase error.
function search(inner,lines,u,v,phi,psi,upper=4){
  let lo=1,hi=upper,ticks=0
  const sense=q=>{
    inner.T=basis(lines,q)
    turn(inner,Math.PI-phi-phase(inner,u))
    const error=wrap(phase(inner,v)+psi)*Math.sign(det(u,v))
    advance(inner,1);ticks++
    return error
  }
  let left=sense(lo)
  if(Math.abs(left)<2e-13)return {q:lo,ticks}
  let right=sense(hi)
  if(Math.abs(right)<2e-13)return {q:hi,ticks}
  if(left>0||right<0)return {q:null,ticks}
  for(let i=0;i<48;i++){
    const q=(lo+hi)/2,z=sense(q)
    if(Math.abs(z)<2e-14)return {q,ticks}
    if(z<0)lo=q
    else hi=q
  }
  return {q:(lo+hi)/2,ticks}
}
function proposal(outer,inner,U,j,method,err=0,upper=4){
  const u=U[j],v=U[1-j]
  const phi=phase(outer,u),psi=phase(outer,v)
  let q=1,ticks=0
  if(method==='search'){
    const result=search(inner,U,u,v,phi,psi,upper)
    q=result.q;ticks=result.ticks
    // Receiver is left to evolve freely throughout rehearsal. The evaluator
    // reads its signed gains again after the same number of elapsed ticks.
    advance(outer,ticks)
    if(q===null)return {ok:false,ticks}
  } else if(method==='analytic'||method==='sizeOnly'||method==='paced'){
    const old=dot(image(outer.T,u),image(outer.T,v))
    const raw=dot(u,v)
    q=Math.sqrt((1-old)*(1-raw)/((1+old)*(1+raw)))
  }
  if(method==='paced'){
    ticks=q>2?46:1  // latency measured for this specific search on the panel pair
    advance(outer,ticks)
  }
  const pre=probes(outer,U)
  const T=basis(U,q),oldU=image(outer.T,u),newU=image(T,u)
  let delta=Math.PI-2*phase(outer,u)+angle(newU)-angle(oldU)
  if(method==='protect')delta=-2*phase(outer,v)
  if(method==='sizeOnly')delta=0
  outer.T=T;turn(outer,delta+err)
  return {ok:true,ticks,q,pre}
}
const tol=1e-9
function result(mode){return {mode,n:0,accepted:0,reversed:0,kept:0,both:0,signs:0,rawBoth:0,immediateRaw:0,oldMax:0,editMax:0,rawMax:0,extraTicks:0,maxWait:0,hold:0}}
function score(r,a,b,j,z){
  const k=1-j
  const ex=Math.abs(b[j].gain+a[j].gain),pr=Math.abs(b[k].gain-a[k].gain)
  const raw=Math.max(Math.abs(b[j].r+a[j].r),Math.abs(b[k].r-a[k].r))
  if(z.pre)r.immediateRaw=Math.max(r.immediateRaw,Math.abs(b[j].r+z.pre[j].r),Math.abs(b[k].r-z.pre[k].r))
  r.n++;r.accepted+=+z.ok;r.extraTicks+=z.ticks;r.maxWait=Math.max(r.maxWait,z.ticks)
  r.reversed+=+(ex<tol);r.kept+=+(pr<tol);r.rawBoth+=+(raw<tol)
  r.both+=+(z.ok&&ex<tol&&pr<tol)
  r.signs+=+(b[j].response===-a[j].response&&b[k].response===a[k].response&&!!a[k].response&&!!a[j].response)
  r.oldMax=Math.max(r.oldMax,pr);r.editMax=Math.max(r.editMax,ex);r.rawMax=Math.max(r.rawMax,raw)
}
const probes=(s,U)=>U.map(u=>read(s,u))
const compare=(a,b)=>Math.max(...a.map((x,i)=>Math.abs(x.gain-b[i].gain)))
// Each stream starts with the two gains it really has. The target here is
// one selective reversal per request. Meter holds expected gains for scoring.
function stream(mode,noise=0){
 const n=128,seed=6102947,os=startRows(seed,n),ins=startRows(seed+27,n)
 const r=result(mode+' '+noise+'deg')
 let shapeMiss=0, signStreams=0,perfect=0,worst=0,quiet=0,oldErrors=[],lineFlips=0,unrelated=0,maxDrift=0
 for(let i=0;i<n;i++){
  const rng=rngFor(seed+9703*i),outer=make('fixed',os[i],rng()*2*Math.PI)
  const initial=rng()*2*Math.PI
  const inner=mode==='search'?make('fixed',ins[i],initial):null
  const target=probes(outer,input).map(o=>o.gain)
  let good=true,correct=true
  for(let m=0;m<64;m++){
    const j=+(rng()>.5),error=(2*rng()-1)*noise*degree
    const unseen=rotate(input[0],2*Math.PI*rng())
    const before=probes(outer,input),off=read(outer,unseen)
    const z=proposal(outer,inner,input,j,mode,error)
    if(z.ok&&Math.abs(z.q-(m%2?1:3))>1e-9)shapeMiss++
    const after=probes(outer,input),other=read(outer,unseen)
    score(r,before,after,j,z)
    oldErrors.push(Math.abs(after[1-j].gain-before[1-j].gain))
    lineFlips+=+(off.response!==other.response)
    unrelated+=+(Math.abs(off.gain-other.gain)>=tol)
    target[j]*=-1
    advance(outer,16);if(inner)advance(inner,16)
    const residual=Math.max(...probes(outer,input).map((o,l)=>Math.abs(o.gain-target[l])))
    if(probes(outer,input).some((o,k)=>o.response!==Math.sign(target[k])))correct=false
    if(residual>=tol)good=false
    worst=Math.max(worst,residual)
  }
  const last=probes(outer,input)
  advance(outer,4096);if(inner)advance(inner,4096)
  const end=probes(outer,input)
  maxDrift=Math.max(maxDrift,compare(last,end))
  quiet+=+(compare(last,end)<tol)
  signStreams+=+correct
  perfect+=+(good&&Math.max(...end.map((o,l)=>Math.abs(o.gain-target[l])))<tol)
 }
 oldErrors.sort((a,b)=>a-b)
 console.log(JSON.stringify({...r,shapeMiss,signStreams,perfect,quiet,worst,maxDrift,p95:oldErrors[Math.floor(.95*oldErrors.length)],unrelated,lineFlips}))
 if(!noise&&['analytic','paced','search'].includes(mode)){assert.equal(perfect,n);assert.equal(shapeMiss,0)}
}
// Rebuild the exact first old pair from each uploaded design row. All four
// old masks. Independently request one edit on either line, following the
// first hold. This explicitly retires the old interval on overwrite.
function learned(mode){
 const r=result('05 '+mode),ins=startRows(609492,bank.length)
 for(const [index,b] of bank.entries())for(let mask=0;mask<4;mask++)for(let j=0;j<2;j++){
   const outer=make('arc',b.row,b.bearing)
   const inner=mode==='search'?make('fixed',ins[index],.17+index):null
   if(inner)advance(inner,4098)
   for(const {k,t} of b.lessons.slice(0,2)){
     const z=scale(input[k],t),o=read(outer,z)
     present(outer,z,o,o.response!==Math.sign(t)*((mask>>k)&1?-1:1),false)
     advance(outer,1)
   }
   advance(outer,4096)
   const a=probes(outer,input)
   assert(a.every((o,k)=>o.response===((mask>>k)&1?-1:1)))
   outer.width=null;outer.method='fixed'
   const z=proposal(outer,inner,input,j,mode),post=probes(outer,input)
   score(r,a,post,j,z)
   advance(outer,4096);if(inner)advance(inner,4096)
   const end=probes(outer,input)
   r.hold+=+end.every((o,k)=>Math.abs(o.gain-(k===j?-1:1)*a[k].gain)<tol)
 }
 console.log(JSON.stringify(r))
 if(mode==='search')assert.equal(r.hold,512)
}
for(const m of ['direct','protect','sizeOnly','analytic','paced','search'])stream(m)
stream('search',1)
for(const m of ['direct','protect','search'])learned(m)
// Learn ALL four associations using the provided first-in rule. Rebuild each
// feasible history for each requested correction. No alternate state in a trial.
function feasible(axes,labels){
  const a=axes.map((v,i)=>angle(scale(v,labels[i]))).sort((x,y)=>x-y)
  return Math.max(...a.map((v,i)=>(a[i+1]??a[0]+2*Math.PI)-v))>Math.PI+1e-10
}
function four(){
 const ins=startRows(311751,bank.length)
 const c={n:0,feasible:0,pairExact:0,allSigns:0,allGains:0,feasibleLost:0,reversedOther:0,largest:0}
 for(const [index,b] of bank.entries())for(let code=0;code<16;code++){
   const labels=b.axes.map((_,k)=>((code>>k)&1)?-1:1)
   if(!feasible(b.axes,labels))continue
   for(const j of [0,1]){
     const outer=make('arc',b.row,b.bearing)
     const inner=make('fixed',ins[index],.271+index)
     for(const [i,{k,t}] of b.lessons.entries()){
       const z=scale(b.axes[k],t),o=read(outer,z)
       const a=present(outer,z,o,o.response!==Math.sign(t)*labels[k],false)
       assert(!a.reject)
       advance(outer,1)
       if(i%2===1)advance(outer,4096)
     }
     advance(inner,8196)
     const old=probes(outer,b.axes)
     assert(old.every((o,k)=>o.response===labels[k]))
     outer.method='fixed';outer.width=null
     const z=proposal(outer,inner,input,j,'search')
     assert(z.ok)
     advance(outer,4096);advance(inner,4096)
     const out=probes(outer,b.axes)
     const requested=labels.map((y,k)=>k===j?-y:y)
     const err=out.map((o,k)=>Math.abs(o.gain-(k===j?-1:1)*old[k].gain))
     const fit=feasible(b.axes,requested),ok=out.every((o,k)=>o.response===requested[k])
     if(ok)assert(fit)
     c.n++;c.feasible+=+fit;c.allSigns+=+ok;c.feasibleLost+=+(fit&&!ok)
     c.pairExact+=+(Math.max(...err.slice(0,2))<tol)
     c.allGains+=+(Math.max(...err)<tol)
     c.reversedOther+=+(out[2].response!==old[2].response || out[3].response!==old[3].response)
     c.largest=Math.max(c.largest,...err.slice(2))
   }
 }
 console.log(JSON.stringify({four:c}))
 assert.equal(c.n,1024);assert.equal(c.pairExact,c.n)
}
four()
// Can the *same* two gains coexist with the other two SIGNS? The controller
// can request the old responses to the other two input directions. This is
// privileged replay. No assignment mask or sign-feasibility answer is passed.
const apply=(T,[a,b])=>add(scale(T[0],a),scale(T[1],b))
function intervalChoice(outer,U,V,j){
 const [u,v]=U, D=det(u,v)
 const target=probes(outer,U).map((o,k)=>o.gain*(k===j?-1:1))
 let lo=0,hi=Infinity
 for(const w of V){
   const h=read(outer,w).response
   if(!h)return null
   const A=h*target[0]*det(w,v)/D, B=h*target[1]*det(u,w)/D
   if(A>0)lo=Math.max(lo,-B/A)
   else if(A<0)hi=Math.min(hi,-B/A)
   else if(B<=0)return null
 }
 if(!(lo<hi))return null
 if(lo<1&&hi>1)return 1
 if(lo===0)return hi/2
 if(hi===Infinity)return lo*2
 return Math.sqrt(lo*hi)
}
function tilt(U,q,r){
 const [u,v]=U,D=det(u,v),B=basis(U,q)
 return [[1,0],[0,1]].map(w=>apply(B,add(scale(u,Math.sqrt(r)*det(w,v)/D),
    scale(v,det(u,w)/Math.sqrt(r)/D))))
}
function replayProposal(outer,inner,U,V,j){
 const u=U[j],v=U[1-j]
 const phi=phase(outer,u),psi=phase(outer,v)
 const {q,ticks}=search(inner,U,u,v,phi,psi)
 advance(outer,ticks)
 if(q===null)return null
 const r=intervalChoice(outer,U,V,j)
 if(r===null)return null
 const T=tilt(U,q,r)
 inner.T=T
 turn(inner,Math.PI-phase(outer,u)-phase(inner,u))
 // Two privileged directional tests, with live responses and no stored labels.
 if(V.some(w=>read(inner,w).response!==read(outer,w).response))return null
 if(U.some((w,k)=>Math.abs(read(inner,w).gain-(j===k?-1:1)*read(outer,w).gain)>1e-9))return null
 const delta=Math.PI-2*phase(outer,u)+angle(image(T,u))-angle(image(outer.T,u))
 outer.T=T;turn(outer,delta)
 const S=dot(T[0],T[0])+dot(T[1],T[1])
 assert(Math.abs(det(...T)-1)<1e-9)
 return {r,aspect:(S+Math.sqrt(S*S-4))/2}
}
function replayFour(){
 const ins=startRows(311751,bank.length)
 const c={n:0,feasible:0,approved:0,both:0,restored:0,allGains:0,declinedUnchanged:0,bad:0,maxGainErr:0,weakest:1}
 const ratios=[],aspects=[]
 for(const [index,b] of bank.entries())for(let code=0;code<16;code++){
  const labels=b.axes.map((_,k)=>((code>>k)&1)?-1:1)
  if(!feasible(b.axes,labels))continue
  for(const j of [0,1]){
   const outer=make('arc',b.row,b.bearing)
   const inner=make('fixed',ins[index],.271+index)
   for(const [i,{k,t}] of b.lessons.entries()){
     const z=scale(b.axes[k],t),o=read(outer,z)
     const a=present(outer,z,o,o.response!==Math.sign(t)*labels[k],false)
     assert(!a.reject);advance(outer,1)
     if(i%2===1)advance(outer,4096)
   }
   advance(inner,8196)
   const old=probes(outer,b.axes)
   assert(old.every((o,k)=>o.response===labels[k]))
   outer.method='fixed';outer.width=null
   const z=replayProposal(outer,inner,input,b.axes.slice(2),j)
   advance(outer,4096);advance(inner,4096)
   const out=probes(outer,b.axes),requested=labels.map((y,k)=>k===j?-y:y)
   const fit=feasible(b.axes,requested)
   c.n++;c.feasible+=+fit
   if(!z){c.declinedUnchanged+=+(compare(old,out)<tol);continue}
   c.approved++;ratios.push(z.r);aspects.push(z.aspect)
   const err=out.map((o,k)=>Math.abs(o.gain-(k===j?-1:1)*old[k].gain))
   const pair=Math.max(err[0],err[1])
   const hit=out.every((o,k)=>o.response===requested[k])
   c.both+=+(hit&&pair<tol);c.allGains+=+(Math.max(...err)<tol)
   c.restored+=+(z.r!==1&&hit&&pair<tol)
   c.maxGainErr=Math.max(c.maxGainErr,pair)
   c.weakest=Math.min(c.weakest,...out.map(o=>Math.abs(o.gain)))
   c.bad+=+(!fit||!hit||pair>=tol)
  }
 }
 aspects.sort((a,b)=>a-b)
 console.log(JSON.stringify({replay:{...c,rmin:Math.min(...ratios),rmax:Math.max(...ratios),
   aspectP95:aspects[Math.floor(.95*aspects.length)],aspectMax:Math.max(...aspects),
   atMost3:aspects.filter(a=>a<=3+tol).length,atMost9:aspects.filter(a=>a<=9+tol).length}}))
}
replayFour()
// END NGI06
```
