# NGI 13 · Can one clock teach another how to divide its time?

**Research handoff for Hilmir and Codex · 26 December 2026**

I connected NGI 12's geometric eligibility test to the Research 042 spring in an isolated simulation. B could recover A's timing preference from a single turn, store it in two additional triads relative to B and reproduce the preferred route after 4,096 disconnected updates. The receiver needed the correct panel order, a known turn boundary and an explicit rule for reading and writing. The teacher's learning had already finished.

**The best next test is to keep the favorite route fixed and change the runner-up.** A learner that remembers only the favorite can pass the original task. There is an observable difference when a second route matters. I tested that distinction with two prescribed examples at the end of this note. Learning those examples from outcomes is the proposed experiment.

This is a pilot for independent replication. The source modules, kernel, Lab, accepted research, training systems and repository are unchanged. No part of this experiment requires a claim about the origin of the numbers 37 or 666.

## 1. The evidence I used

- The meshes embedded in the NGI 11 and 12 viewers agree with Research 043. The three seam groups have six vertices each. The nested display contains 36 shell vertices and one center. The empty diameter ball rule considers all 666 unordered pairs. At clearance factor 0.84 a scan at 1,440 midpoint angles reproduced 51 always open, 147 switching and 468 always blocked on that grid. This sampled check is weaker than root isolation.
- The sampled cross-shell fractions are identical, $84/216=42/108=7/18$. Selecting the 216 by itself gave no preference here. The BV19 query count is a different observation. The earlier 32 triangular facets belong to the extension A hull. For a closed triangulated hull with 18 vertices, Euler's formula gives $2V-4=32$.
- The inspector viewer records 25 changes of purchase in 32 paired examples. In its separate high-evidence comparison, transferring A's experience saved 685 errors against shuffled allocation when reliability was shared and cost 643 extra errors under opposite reliability. These are supplied aggregate counts. The ordinary low-exposure result was inconclusive. I carried that warning into the switched-demand control below.
- I used the 512 physical timing vectors in ThirtySeven.html under the resize key. I did not retrain them. The separate nearest-partner experiment, the sixfold cube gate and the 40.22% relative Brier-loss reduction concern different questions.

## 2. Can B infer the learned movement?

Use the three outer vertices **O3, O10, O0**, each paired with inner **I1** in that order. These are material vertex labels. I1 has global index 19. The receiver observes one spring. In this proposed interface the spring acts when any of the three pairs is eligible. The windows are disjoint in this trial. No vertex label or teacher coefficient is sent to B.

At fixed clearance factor $b=0.885$, the inner scale still follows the geometric envelope $bL(\theta)$. The three angular windows have a common width $W\simeq50.266814^\circ$. Their centers are approximately $75.878511^\circ$, $195.878511^\circ$ and $315.878511^\circ$. The 120° spacing is the useful property.

Let $e_i=(\cos\psi_i,\sin\psi_i)$ for these centers and $w=(u,v)$ with $\|w\|\le0.75$. The timing density in physical radians is $(1+w\cdot e(\theta))/(2\pi)$. Integration over each window gives its fraction of a turn.

$$
d_i=\frac{W}{2\pi}+\frac{\sin(W/2)}{\pi}\,w\cdot e_i.
$$

The three directions satisfy $\sum_i e_i=0$ and $\sum_i e_ie_i^\mathsf{T}=\tfrac32 I$. Consequently

$$
\boxed{\sum_i d_i=\frac{3W}{2\pi}},\qquad
\boxed{w=\frac{2\pi}{3\sin(W/2)}\sum_i d_i e_i}.
$$

**Counting all open ticks together loses the entire timing preference.** The sum stays at 41.8890% in continuous time. Recording each run separately recovers both coefficients. The calculation assumes the fixed window geometry and known registration. A cyclic labeling error rotates the recovered vector. When the clearance factor also varies with the learned vector, the boundaries move and the inverse above is generally biased.

### How B observes a spring pulse

With both accumulators clamped at zero, gain disabled and the historical spring acting, B can subtract its own predicted free update. Write $h_*=\log((1+\sqrt5)/2)$ and use the freshly computed $z_{t+1}$.

$$
r_t=v_{t+1}-0.8v_t-0.05z_{t+1}+0.30(h_t-h_*)
=-0.10\,g_t(h_t-h_*)\exp[-2(h_{A,t}-h_*)^2].
$$

Here $g_t$ is the new binary eligibility switch. B counts consecutive ticks with $|r_t|>10^{-8}$, starting from a registered zero bearing in a closed gap. It knows the direction, period of 360 ticks and local dynamics. The decoder uses only the three ordered counts. The simulator separately scores its output against the teacher. The spring can be invisible at $h_t=h_*$ even when eligible.

Across the full script, 922,320 clean pulse classifications had zero mismatches. Some schedules repeat. The script checks 2,766,960 individual eligibility values by independently inverting the time map and testing the 37 sites directly against the interval schedules. These are deterministic checks, with no sensor noise. The largest observed closed residual was below $5\times10^{-18}$ and the smallest open residual exceeded $6.2\times10^{-4}$.

For the 512 original vectors the continuous inversion error stayed below $1.3\times10^{-15}$. Sampling at 360 ticks gave mean Euclidean vector error **0.00889** before clipping. Applying the same inverse to the equal-mean-width resizing schedules gave **0.06938**. I therefore used timing alone for teaching.

## 3. Where the copy survives

Clip the measured vector to the permitted disk of radius $R=0.75$. Let its polar coordinates be $(r,\phi)$. Use B as a phase reference and allocate two extra triads. Write them as rotated copies of B at relative angles

$$
\phi_\pm=\phi\pm\arccos(r/R).
$$

After the hold, read each triad's common bearing relative to B and form

$$
\widehat{w}=\frac R2\left[e(\phi_+)+e(\phi_-)\right].
$$

At zero amplitude any antipodal pair works. This construction is insensitive to a common rotation of the three stored triads. Their relationship to the physical destination labels still requires registration.

The three cells run the free 042 update for 4,096 ticks with zero accumulators. No rewards, message, saved timing vector or teacher interaction enter that loop. In exact arithmetic common rotations commute with the free oscillator update wherever every radius and the circular mean direction are defined. Starting from rotated copies therefore protects the relative offsets. The maximum drift from the clipped vector in this test was below $2.0\times10^{-15}$. That bound describes these runs. It gives no guarantee for independent perturbations.

| Timing-only schedule used after teaching | Time on intended route | Expected sign accuracy in a separate packet test |
|---|---:|---:|
| Uniform | 13.963% | 53.828% |
| Original learned timing | 24.012% | 57.410% for original O3 |
| B's copy after 4,096 ticks | 23.970% | 57.398% |
| Same copy with a 120° registration slip | 9.052% | 52.120% |
| Longest observed opening, then maximum timing bias | 24.103% | 57.428% |

Each of the 512 learned vectors was tested in all three cyclic orientations. The **1,536 cases** comprise correlated rotations of the same bank. B preferred the intended route in all 1,536. With the slip it preferred that route in zero. The longest-opening control also identified the winner in all 1,536. It uses a single three-way label and a known maximum-strength timing rule. It has no simulated storage cost here.

The full copy better reproduced the allocation across all three openings. Mean per-case root-mean-square error of the three continuous time fractions was **0.0684 percentage points** for the copy versus **0.5144** for the label. Storing two ordinary coefficients could implement the same schedule more cheaply. This study uses an explicit phase writer, a calibrated decoder, extra triads and temporary counts. It establishes no spontaneous copying or resistance to drift.

## 4. Does an opening carry an independent message?

I ran a separate experiment using the recovered schedules to set spring availability. Each test uses **one selected pair at a time**. There are no three simultaneous independent receivers. I reset the 042 packet states between tests. The 4,096-tick hold in Section 3 stores the timing rule. The payload is a new bit presented later to a fresh pair.

At frame start, multiply all of A's oscillator coordinates by $1\pm0.01$ with balanced signs. For 12 ticks the chosen window gates the 042 spring. Both accumulators remain zero. I used the Lab's write function with spring only, receiver tilt zero, and all 16 combinations of preparation counters 0–3. Launch times run over the 360 midpoints of a turn. The receiver knows the frame end and counter calibration. It receives neither the launch angle nor the gate sequence.

For each counter pair and delay, calibrate the positive and negative final $(h_B,v_B)$ templates using a completely open frame. Classify the observed endpoint by the nearer template. Apply independent Gaussian readout noise of standard deviation $10^{-9}$ in each model coordinate, at the endpoint only. I integrated the probability of a correct decision along the template separation using a normal CDF approximation. For signed endpoints $x_+,x_-$, template midpoint $c$ and unit vector $n$ directed toward the positive template, the score is

$$
\tfrac12\left[\Phi\left(\frac{(x_+-c)\cdot n}{\sigma}\right)
+\Phi\left(\frac{(c-x_-)\cdot n}{\sigma}\right)\right].
$$

These are expected accuracies conditional on the model and initial states. The calculation caches identical 12-tick schedules. The 512 motions yield only 24 distinct packet masks. Multiplying the counts of launches, counters and schedules would overstate the independent evidence.

| Motion from the original 512 vectors | O3 sign | O10 sign | O0 sign |
|---|---:|---:|---:|
| Uniform | 53.83% | 53.83% | 53.83% |
| Timing only | 57.41% | 52.05% | 52.11% |
| Resizing only | 54.33% | 53.54% | 53.70% |
| Timing and resizing, mean width increased | 58.26% | 51.93% | 52.05% |
| Timing and resizing, mean width matched | 57.75% | 51.89% | 51.96% |
| Matched motion rotated by 120° | 51.96% | 57.74% | 51.89% |

The equal-width schedule improved O3 in 512 of 512 cases. The two alternatives both lost accuracy. The equal-weight average gain across the three routes was only **0.036 percentage points**. Equal mean width does not equalize work, acceleration or computation. With this template, partially open frames usually gave chance performance. A receiver given the correct mask for calibration would score 59.65% on the equal-width target. An always-open frame gives 85.34% at this noise level and spends considerably more contact time.

### Limits that matter for interpretation

- For the matched-width O3 schedule, the expected sign score fell from 57.75% at cutoff to 53.84% after 16 free updates and 50.03% after 60. With one counter of sender calibration error the cutoff score fell to 50%. At noise $10^{-10}$ and $10^{-8}$ the matched cutoff scores were 60.96% and 52.52%.
- Full closure and a spring enabled only on the very first tick both gave 50%. The spring samples the old sender position. A's amplitude first affects its updated position, which can enter the spring on the next tick.
- A common turn of $\pm0.025$ radians in A left B's shell readings identical in the checked runs. With zero accumulators, defined circular means and an externally fixed gate schedule, this follows from rotation equivariance. The shell drive sees norm and counter. A common turn preserves both. In Section 3 an added reader converts **relative** phase to an actuator setting. That is a different information path. Historical smoothing or an explicit phase sensor changes the premise.

## 5. A task where second place matters

I designed two demand distributions over O3, O10 and O0. In both, the first route gets half of all requests. In one world the remaining demand splits 45% and 5%. In the other those two shares exchange places. The teacher's desired motion was calculated analytically for these two examples. No outcome learning took place in this section.

For demand fractions $p_i$, expected contact is

$$
J(w)=\frac W{2\pi}+\frac{\sin(W/2)}{\pi}\,w\cdot q,\qquad q=\sum_i p_i e_i.
$$

For $q\ne0$, the optimum in the allowed disk is $w=0.75q/\|q\|$. For the two examples, this vector points **54.1825°** to either side of the first window center. Both teachers have the same longest opening. The receiver gets the same one-turn observation procedure and the same isolated 4,096 updates as before. Demand enters the teacher design and grader only.

| Policy | Weighted contact, either world | Expected sign, world 1 | Expected sign, world 2 |
|---|---:|---:|---:|
| Uniform | 13.963% | 53.828% | 53.828% |
| Keep only the winner | 16.498% | 54.761% | 54.761% |
| Analytic teacher | 18.295% | 55.394% | 55.394% |
| B uses its own copy | 18.294% | 55.394% | 55.345% |
| B receives the other world's copy | 12.636% | 53.343% | 53.392% |

The wrong copy still favors the correct first route. It spends time on the wrong secondary route. In these examples it does worse than uniform motion. The small difference between copied sign scores comes from tick sampling. Continuous-time weighted contact and sign decoding measure different outcomes.

## 6. Proposed work for Codex

**Can a clock learn which secondary route matters, transfer that preference and withdraw it when the environment changes?** Please keep NGI 13 standalone and preserve the earlier studies. Start by independently reproducing the pilot, including the negative controls.

1. **Learn from outcomes.** Randomize the favorite across the three physical positions. Balance the two demand splits within each favorite. Start with the NGI 12 feedback law using observed phase and the success on the requested route. Hide demand shares, the optimal vector, the alternative outcomes and the future switch. Compare training on contact with training on a correctly decoded fresh bit. Hold out new mounting angles, random streams and demand splits. Freeze the decoder before evaluation.
2. **Remove the teacher.** Let B observe one registered turn. Then cut all A inputs, rewards and coefficient access. Use a receiver function that has access only to its own local history and known calibration. Compare immediate replay and replay after 4,096 free updates. Log disturbance of all protected signs, margins and undo capability. Account for the extra triads or explicitly demonstrate safe reuse.
3. **Require a reason to copy.** Compare uniform timing, longest opening, two scalar coefficients with identical precision, a phase copy, a cyclic label error, a shuffled teacher with the same favorite, a reversed secondary preference and the known-demand optimum. Verify shared, independent and opposing conditions as in NGI 11. Include acquisition cost and the option to decline a stale copy.
4. **Test actual use.** Run a continuous stream without resetting the sender and receiver between packets. Measure launch synchronization, counter mismatch, uncertain starting sector, missed pulses, noise during storage and packet overlap. First test one spring. Treat any extension to three distinct receivers as a separate intervention and charge for it.
5. **Decide by delivered outcomes.** Report correct bits per total update including teaching and waiting, paired by fresh training history. Give the distribution of errors on each route, a matched resource comparison and a confidence interval clustered by history. Check for a useful improvement over the longest-opening control when the second route matters. Preserve a tie with the scalar baseline or any negative result. Count a win in opening time separately from a win in sign accuracy.

**A useful visual for the viewer** would put the three observed pulse lengths beside the teacher's and receiver's dwell times. Keep the favorite highlighted while toggling which secondary route has demand. Show sign accuracy and the post-disconnection delay alongside the openings.

## Reproduction

I ran the appendix with Node 24.24.0 and the [Research 042 Lab modules at revision 9ef7dec](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/9ef7dec6ea3b7a8d7e7f3f67ddd6896697bf69ae/notebook/TriOcta_Lab/web). It reads the three viewer files as data. It also checks the source geometry JSON. The input reports are the NGI 11 inspector and counts notes and the NGI 12 report and methods. The full underlying training archives and BV19 arrays were outside this replay.

From a study folder beside the toy checkout and the two existing local research folders, save the handoff as NGI_13.md and run in Command Prompt.

~~~cmd
python -c "from pathlib import Path; s=Path('NGI_13.md').read_text(encoding='utf-8'); Path('pilot13.mjs').write_text(s.split('// BEGIN '+'PILOT13')[1].split('// END '+'PILOT13')[0],encoding='utf-8')"
node pilot13.mjs ..\.. ..\NGI_12_20261226\ThirtySeven.html ..\NGI_11_20261226\counts\Simplex.html ..\NGI_11_20261226\Inspector.html
~~~

The output lists continuous open fractions first. The following columns use the order printed under Direct tests. These are the four delays at baseline noise, mask-specific calibration, wrong sender counter, low noise and high noise. Compare rounded summaries across runtimes. Treat the small floating-point residuals as implementation checks.

### Input SHA-256 digests

~~~text
92e89e9eb4b1f541ab20d6f53b6f05bc8839598eba4187c37d53c5778d1fd45d  Simplex.html
89c7849c41ceb0815b494f3021f848dee3f2d47c2040d6ccc5a3eb8ba42a2418  ThirtySeven.html
15c1c9e8e5f55d29db3221426a7883c6f22d5e388ce363ed3403858eef1b505c  Inspector.html
fa23f335a4b7781cf413907ec2da4b55512ec374f45c5b61f63c828001e1e51b  portal-math.js
1f9fd6e775f42cd027944ef61605c354d290c38054b9212951ff4892060b98bb  portal-gate-math.js
~~~

### Runnable pilot

~~~js
// BEGIN PILOT13
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
import assert from 'node:assert/strict'
const [repo,viewer,simplex,inspector] = process.argv.slice(2)
const lab = name=>import(pathToFileURL(resolve(repo,'notebook/TriOcta_Lab/web',name+'.js')).href)
const {portalPhysics:P,target}=await lab('portal-math')
const {prepared,write,free}=await lab('portal-gate-math')
function load(file,key='data'){
  let line=readFileSync(file,'utf8').split('const '+key+'=')[1].split('\n')[0]
  for(let j=line.lastIndexOf('}');j>0;j=line.lastIndexOf('}',j-1)){
    try{return JSON.parse(line.slice(0,j+1))}catch{}
  }
  throw Error('Missing JSON in '+file)
}
const data=load(viewer),mesh=load(simplex,'mesh'),info=load(inspector)
const {shell,faces,resize}=data
assert.deepEqual({shell,faces},mesh)
const source=JSON.parse(readFileSync(resolve(repo,'notebook/043_Monster_Cube/geometry.json'),'utf8'))
assert.deepEqual(shell,source.shell);assert.deepEqual(faces,source.faces)
assert.equal(resize.length,512)
console.log('Inspector choices changed',info.trans.filter(x=>x.weakPaid!==x.strongPaid).length,
            'of',info.trans.length,'errors saved vs shuffle',info.shuffle.map(s=>[s.case,s.shuffledErrors-s.ownErrors]))
const {cos,sin,PI,hypot,abs,sqrt,exp,max,min,floor}=Math, tau=2*PI,rad=PI/180
const array=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const sum=xs=>xs.reduce((a,b)=>a+b,0),mean=xs=>sum(xs)/xs.length
const dot=(w,t)=>w[0]*cos(t)+w[1]*sin(t),mod=x=>x-floor(x)
const out=x=>+x.toFixed(8)
const neighbors=shell.map(()=>new Set()),edges=new Map()
for(const f of faces)f.forEach((a,j)=>{
  const b=f[(j+1)%f.length],key=[min(a,b),max(a,b)].join(',')
  neighbors[a].add(b);neighbors[b].add(a)
  edges.set(key,(edges.get(key)||0)+1)
})
const groups=Array.from(edges).filter(e=>e[1]===2).map(([k])=>{
  const [a,b]=k.split(',').map(Number)
  return [...new Set([...neighbors[a],...neighbors[b]])].sort((x,y)=>x-y)
}).sort((a,b)=>a[0]-b[0])
assert.deepEqual(groups.map(g=>g.length),[6,6,6])
assert.equal(new Set(groups.flat()).size,18)
const group=shell.map((_,i)=>groups.findIndex(g=>g.includes(i)))
console.log('Groups',groups)
function pose(t,b){
  const a=b/(2*cos((mod(t*3/tau)-.5)*tau/3)),c=a*cos(t),s=a*sin(t)
  return [...shell,...shell.map(([x,y,z])=>[c*x-s*y,s*x+c*y,a*z]),[0,0,0]]
}
function open(p,i,j){
  const a=p[i],b=p[j]
  for(let k=0;k<37;k++)if(k!==i&&k!==j){
    const q=p[k]
    if((a[0]-q[0])*(b[0]-q[0])+(a[1]-q[1])*(b[1]-q[1])+(a[2]-q[2])*(b[2]-q[2])<=1e-11)return false
  }
  return true
}
const pairs=[]
for(let i=0;i<37;i++)for(let j=i+1;j<37;j++)pairs.push({i,j,count:0})
const scans=1440
for(let n=0;n<scans;n++){
  const p=pose(tau*(n+.5)/scans,.84)
  for(const q of pairs)q.count+=+open(p,q.i,q.j)
}
console.log('Sampled always/switch/never',[pairs.filter(q=>q.count===scans).length,
  pairs.filter(q=>q.count>0&&q.count<scans).length,pairs.filter(q=>!q.count).length])
for(const same of [false,true]){
  const sub=pairs.filter(q=>q.i<18&&q.j>=18&&q.j<36&&(group[q.i]===group[q.j-18])===same)
  console.log('Same group?',same,sub.length,'ever',sub.filter(q=>q.count).length)
}
const slots=360,L=12,full=(1<<L)-1,ids=[3,10,0],zero=[0,0]
const e=t=>[cos(t),sin(t)]
const T=(t,w)=>(t+w[0]*sin(t)+w[1]*(1-cos(t)))/tau
const rot=([x,y],t)=>[x*cos(t)-y*sin(t),x*sin(t)+y*cos(t)]
function arc(i,w,mode){
  const r=hypot(...w),seed=(group[i]*120-45)*rad
  function test(t){
    const q=mode==='equal'?(dot(w,t)-r*r/2)/(1+r/2):dot(w,t)
    return open(pose(t,.885+.14*q),i,19)
  }
  assert(test(seed))
  function end(s){
    let a=seed,b=a+s*80*rad
    assert(!test(b))
    for(let j=0;j<42;j++){const m=(a+b)/2;if(test(m))a=m;else b=m}
    return (a+b)/2
  }
  const lo=end(-1),hi=end(1)
  return {lo,hi,mid:(lo+hi)/2,width:hi-lo}
}
const base=ids.map(i=>arc(i,zero,'fixed'))
console.log('Angle windows (deg)',base.map(q=>[q.lo/rad,q.hi/rad].map(out)))
const W=base[0].width
const recover=d=>[0,1].map(k=>tau/(3*sin(W/2))*sum(d.map((x,i)=>x*e(base[i].mid)[k])))
const dist=(a,b)=>hypot(a[0]-b[0],a[1]-b[1])
function schedule({lo,hi},clock){
  const start=T(lo,clock),span=T(hi,clock)-start
  const bits=array(slots,j=>+(mod((j+.5)/slots-start)<span))
  return {span,bits}
}
function hist(bits){
  const h=new Map()
  let m=sum(bits.slice(0,L).map((v,i)=>v<<i))
  for(let i=0;i<slots;i++){
    h.set(m,1+(h.get(m)||0))
    m=(m>>1)|(bits[(i+L)%slots]<<(L-1))
  }
  return h
}
const histograms=new Map(),errorExact=[],errorSlots=[],totals=[],biasWrong=[]
const masks=new Set([0,full])
for(const w of resize){
  const wr=rot(w,tau/3)
  const fixed=base.map(a=>schedule(a,w))
  totals.push(sum(fixed.map(f=>f.span)))
  errorExact.push(dist(w,recover(fixed.map(f=>f.span))))
  errorSlots.push(dist(w,recover(fixed.map(f=>mean(f.bits)))))
  const scaled=ids.map(i=>arc(i,w,'equal'))
  biasWrong.push(dist(w,recover(scaled.map(a=>schedule(a,w).span))))
  for(const [k,i] of ids.entries()){
    const bare=arc(i,w,'raw')
    for(const [name,a,c] of [['uniform',base[k],zero],['timing',base[k],w],
        ['size',bare,zero],['both',bare,w],['equal',scaled[k],w],['rotate',arc(i,wr,'equal'),wr]]){
      const {span,bits}=schedule(a,c),h=hist(bits),key=name+' O'+i
      if(!histograms.has(key))histograms.set(key,[])
      histograms.get(key).push({span,h})
      for(const m of h.keys())masks.add(m)
    }
  }
}
console.log('Masks',masks.size,'timing sum min/max',min(...totals),max(...totals))
console.log('Coefficient errors exact max, sampled mean/max, misapplied mean',
 max(...errorExact),mean(errorSlots),max(...errorSlots),mean(biasWrong))
const prep=['A','B'].map(side=>array(4,c=>prepared(side,0,c,'Z')))
const pair=(ac,bc)=>[prep[0][ac],prep[1][bc]]
const steps=m=>array(L,i=>({i,enabled:Boolean(m&(1<<i))}))
function pass(m,ac,bc,sign,kind='scale'){
  const plan={steps:steps(m),stop:L}
  const {b}=write(pair(ac,bc),{a:'Z',b:'Z',message:kind,beta:0,route:'spring'},plan,sign)
  assert(Number.isFinite(b.h)&&Number.isFinite(b.v)&&b.m===0)
  return b
}
const lags=[0,16,60,128],store=new Map()
let phaseGap=0,firstGap=0
for(const bits of [1,3,63,63<<6,1<<11])masks.add(bits)
for(const m of masks){
  const rows=[]
  for(let ac=0;ac<4;ac++)for(let bc=0;bc<4;bc++){
    const x=[1,-1].map(s=>pass(m,ac,bc,s)),p=[1,-1].map(s=>pass(m,ac,bc,s,'phase'))
    const obs=b=>[b.h,b.v]
    const series=[];let t=0
    for(const lag of lags){
      while(t<lag){for(const b of [...x,...p])free(b,'Z');t++}
      series.push(x.map(obs))
      phaseGap=max(phaseGap,dist(...p.map(obs)))
      if(m===1)firstGap=max(firstGap,dist(...x.map(obs)))
    }
    rows.push(series)
  }
  store.set(m,rows)
}
console.log('Max phase gap, amplitude first-slot-only gap',phaseGap,firstGap)
function cdf(x){
  if(x===0)return .5
  const a=abs(x),t=1/(1+.2316419*a)
  const q=exp(-a*a/2)/sqrt(tau)*t*(.319381530+t*(-.356563782+t*(1.781477937+t*(-1.821255978+t*1.330274429))))
  return x<0?q:1-q
}
function score(m,li,sigma,mode){
  return mean(store.get(m).map((row,k)=>{
    const [x,y]=row[li]
    if(mode==='oracle')return cdf(dist(x,y)/(2*sigma))
    const [a,b]=store.get(full)[mode==='offset'?(k+4)%16:k][li]
    const n=dist(a,b)
    if(n===0)return .5
    const z=q=>sum(q.map((val,i)=>((val-b[i])-.5*(a[i]-b[i]))*(a[i]-b[i])))/(n*sigma)
    return .5*(cdf(z(x))+cdf(-z(y)))
  }))
}
const settings=[[0,1e-9,'fixed'],[1,1e-9,'fixed'],[2,1e-9,'fixed'],[3,1e-9,'fixed'],
   [0,1e-9,'oracle'],[0,1e-9,'offset'],[0,1e-10,'fixed'],[0,1e-8,'fixed']]
const scores=new Map([...masks].map(m=>[m,settings.map(a=>score(m,...a))]))
console.log('Direct tests',settings)
for(const m of [0,1,3,1<<11,63,63<<6,full])console.log(m,scores.get(m).map(out).join(' '))
const rates=new Map()
for(const [name,records] of histograms){
  const x=records.map(q=>settings.map((_,j)=>sum([...q.h].map(([m,n])=>n*scores.get(m)[j]))/slots))
  rates.set(name,x)
  console.log(name,out(mean(records.map(q=>q.span))),settings.map((_,j)=>out(mean(x.map(r=>r[j])))).join(' '))
}
for(const key of ['timing','equal','rotate']){
  const vs=ids.map(i=>rates.get(key+' O'+i).map((r,k)=>r[0]-rates.get('uniform O'+i)[k][0]))
  console.log(key,'improved',vs.map(v=>v.filter(y=>y>1e-12).length),'mean gain pooled',mean(vs.flat()))
}
// An observer on B measures the union of three windows, with one force at most.
const observed=[],wrongLaw=[]
let errors=0,minOn=Infinity,maxOff=0,readCount=0
let geometryChecks=0
function verifySamples(spans,w,mode){
  for(let n=0;n<slots;n++){
    let x=0,y=tau
    for(let a=0;a<44;a++){
      const t=(x+y)/2
      if(T(t,w)<(n+.5)/slots)x=t;else y=t
    }
    const t=(x+y)/2,r=hypot(...w)
    const q=mode==='timing'?0:(dot(w,t)-r*r/2)/(1+r/2)
    const points=pose(t,.885+.14*q)
    ids.forEach((id,k)=>{
      assert.equal(+open(points,id,19),spans[k][n])
      geometryChecks++
    })
  }
}
function observe(w,mode,j){
  const spans=ids.map((id,k)=>schedule(mode==='timing'?base[k]:arc(id,w,'equal'),w).bits)
  verifySamples(spans,w,mode)
  const a=P.copy(prep[0][j%4]),b=P.copy(prep[1][floor(j/4)%4])
  const lengths=[];let last=false
  for(let n=0;n<slots;n++){
    const count=sum(spans.map(t=>t[n]));assert(count<=1)
    const v=b.v,h=b.h,force=count?-.1*(h-target)*P.gate(a.h):0
    free(a,'Z');P.step(b,0,-.30*(h-target)+force,.8,'Z')
    const residual=abs(b.v-.8*v-.05*b.z+.30*(h-target))
    const heard=residual>1e-8
    if(heard&&!last)lengths.push(0)
    if(heard)lengths[lengths.length-1]++
    last=heard
    if(count)minOn=min(minOn,residual);else maxOff=max(maxOff,residual)
    if(heard!==Boolean(count))errors++
    readCount++
  }
  assert.equal(lengths.length,3)
  const estimate=recover(lengths.map(n=>n/slots))
  return {err:dist(w,estimate),via:estimate,b,lengths}
}
for(const [j,w] of resize.entries()){
  const {err}=observe(w,'timing',j)
  observed.push(err);wrongLaw.push(observe(w,'equal',j).err)
}
console.log('Local observer',readCount,errors,'max off/min on',maxOff,minOn,
 'timing error mean/max',mean(observed),max(...observed),'wrong law mean',mean(wrongLaw))
// Write the measured vector into two additional triads relative to B.
// No teacher data, reward, template or stored vector enters the evolution.
const R=.75
function limit(w){const f=max(1,hypot(...w)/R);return w.map(x=>x/f)}
function encode(b,w){
  const phi=Math.atan2(w[1],w[0]),beta=Math.acos(min(1,hypot(...w)/R))
  return [b,...[1,-1].map(sign=>{
    const cell=P.copy(b);P.transform(cell,'turn',phi+sign*beta);return cell
  })]
}
function decode([b,c,d]){
  const a=P.angle(b),x=e(P.angle(c)-a),y=e(P.angle(d)-a)
  return x.map((v,i)=>R*(v+y[i])/2)
}
function hold(cells){
  for(let u=0;u<4096;u++)for(const s of cells)free(s,'Z')
  return decode(cells)
}
function deploy(w,k){
  const {span,bits}=schedule(base[k],w),h=hist(bits)
  const acc=sum([...h].map(([m,n])=>n*scores.get(m)[0]))/slots
  return {span,acc}
}
const maximumIndex=xs=>xs.indexOf(max(...xs))
const rows=[]
for(const [j,trained] of resize.entries())for(let k=0;k<3;k++){
  const w=rot(trained,k*tau/3)
  const {b,via,lengths}=observe(w,'timing',j)
  const raw=limit(via)
  const kept=hold(encode(b,raw))
  const wrong=rot(kept,tau/3)
  const destination=q=>maximumIndex(base.map(a=>schedule(a,q).span))
  const teacher=deploy(w,k),student=deploy(kept,k),slip=deploy(wrong,k)
  const label=maximumIndex(lengths)
  const simple=e(base[label].mid).map(x=>R*x)
  const discrete=deploy(simple,k)
  const patternError=q=>sqrt(mean(base.map(a=>(schedule(a,q).span-schedule(a,w).span)**2)))
  rows.push({labelCorrect:+(label===k),winnerTime:discrete.span,winnerAcc:discrete.acc,
    copyRMS:patternError(kept),winnerRMS:patternError(simple),
    teacher:teacher.span,student:student.span,slip:slip.span,
    erased:deploy(zero,k).span,accuracy:student.acc,slippedAccuracy:slip.acc,
    recoveredError:dist(w,kept),drift:dist(raw,kept),right:+(destination(kept)===k),
    wrongRight:+(destination(wrong)===k),agree:+(destination(w)===destination(kept)),
    improved:+(student.span>W/tau),beatsUniform:+(student.acc>rates.get('uniform O3')[0][0])})
}
console.log('Hold comparisons',rows.length,'observer reads/errors',readCount,errors,maxOff,minOn)
for(const key of Object.keys(rows[0])){
  const values=rows.map(r=>r[key]);assert(values.every(Number.isFinite))
  console.log(key,'mean/max/min/sum',mean(values),max(...values),min(...values),sum(values))
}
console.log('Direct geometry comparisons',geometryChecks)
assert.equal(errors,0)
assert.equal(phaseGap,0)
assert.equal(firstGap,0)
assert(max(...errorExact)<1e-10)
assert(rows.every(r=>r.drift<1e-10))
// Two deliberately prescribed teaching examples. The receiver never sees demand.
const mix=(p,f)=>sum(p.map((a,i)=>a*f(i)))
const demand=[[.50,.45,.05],[.50,.05,.45]]
const ideal=demand.map(p=>{
  const v=[0,1].map(j=>mix(p,i=>e(base[i].mid)[j]))
  return v.map(x=>R*x/hypot(...v))
})
const copies=ideal.map(w=>{
  const {via,b,lengths}=observe(w,'timing',0)
  assert.equal(maximumIndex(lengths),0)
  return hold(encode(b,limit(via)))
})
for(const [j,p] of demand.entries()){
  const choices={uniform:zero,winner:e(base[0].mid).map(a=>a*R),
                 optimal:ideal[j],copy:copies[j],swapped:copies[1-j]}
  for(const [arm,q] of Object.entries(choices)){
    const d=ids.map((_,i)=>deploy(q,i))
    console.log('Designed',j,arm,'weighted open, sign',out(mix(p,i=>d[i].span)),out(mix(p,i=>d[i].acc)))
  }
}
assert.equal(errors,0)
console.log('All local reads, errors, direct comparisons',readCount,errors,geometryChecks)
// END PILOT13
~~~
