# NGI 11 · Who checks the inspector?

**Research handoff for Hilmir and Codex**

The inner clock already knows when to request an inspection. Can an outer clock learn whether the inspector is still reliable from what happened on the chosen road? Under the NGI 10 simulation assumptions, there is an angular measurement for that. There is also a precise limit on what the same observations tell us about the value of paying.

**Recommendation.** Keep gradual updates as the default. Test this use of the seventh triad separately from provisional voting. The new measurement tracked inspector quality in a pilot. The decision policy has yet to show a convincing overall gain against the frozen NGI 10 policy. Start with the evidence check below, then run the two matched worlds in Section 3.

## 1. NGI 10 evidence check

I read the supplied report, methods and embedded data from Doubt.html. The appendix checked all 39 displayed events for agreement of the recorded numerical and geometric choices, scores and feedback-bit arithmetic. It also read the 388 aggregate rows. The full original generator and 107.7 million individual decisions were outside this review.

**Please check visit 27 against the original generator and paired.csv.** The caption says only the chosen road worked in the lasting branch. Both the lasting and brief records have `tie = 1`, `y = 1`, `route = +1` and `word = 622`. The field `road` differs. If the tie flag means both outcomes agree, both roads worked in both worlds. Verify how the grader treats the road field on ties. The observed evidence is identical either way. A caption that stays within the evidence would read “Both clocks checked, opposed A and arrived on time. Their next three observations will differ.”

At visits 28–30 both receive word 624. Three successful opposite choices in the lasting branch end at −0.953636. Three misses in the brief branch end at +0.953636. This reproduces the reported difference in final opinions.

Aggregating the four challenge worlds at 95% inspector accuracy, unrestricted checks and price 0.10 gives the following totals.

| Policy | Checks | Avoidable mistakes | Cost |
|---|---:|---:|---:|
| Two surprises, gradual | 114,986 | 49,099 | 60,597.6 |
| Learned regions, gradual | 68,574 | 50,359 | 57,216.4 |
| Learned regions plus provisional trial | 64,928 | 50,701 | 57,193.8 |

The provisional version saved 3,646 checks at the expense of 342 more mistakes. The cost difference is 22.6, about 0.04% of the learned gradual cost. No paired uncertainty for that difference is implied here. The cost excludes extra hardware, angular movement and computation. These are numerical policy aggregates, separate from the small seven-triad live test.

## 2. A quality estimate using observations from paid checks

Freeze the default road $D$ before consulting the inspector. Let $C$ denote the inspector's recommendation and let $Y$ be the arrival bit after following it. Roads use signs $-1,+1$. On a paid visit form two observable signs,

$$
H=DC, \qquad Z=H(2Y-1).
$$

$H$ measures agreement. $Z$ also accounts for what happened. These computations use the default already available to the learner and one chosen outcome.

For the proof only, let $G$ denote the good road when exactly one works and zero on ties. Let $q$ be the inspector's conditional accuracy on unique-road visits in a given block. Suppose that the check is requested before seeing the cue, the same $q$ applies across the selected unique-road states conditional on the default and good road, and the cue on each tie type is a fair coin conditional on the default. The paid choice must follow the cue.

- On a unique road, $2Y-1=CG$, hence $Z=DG$ regardless of inspector accuracy. The conditional mean of $H$ is $(2q-1)DG$.
- On a tie, both conditional means vanish because the cue is fair, even when every tie is a failure.

Writing $m=E[DG\mid\text{paid}]$, the vector of means is

$$
\boxed{(E[Z],E[H])=m(1,2q-1)}
$$

where both expectations are on paid visits. If $m\ne0$, its angle modulo a half-turn satisfies

$$
\tan\phi=2q-1,\qquad q=\frac{1+\tan\phi}{2}.
$$

Inspector accuracy of 95% gives 41.987°. At 70% it gives 21.801°. A 30° boundary corresponds to $q=(1+1/\sqrt3)/2\approx0.788675$. I chose that split to discriminate these simulated regimes. Its position has no established optimality for Ryuki.

**Limits.** When $m=0$ the vector vanishes. Small $|m|$ makes the angle noisy. Opposite signs can cancel when pooling advisers. Changing reliability within a block gives a weighted mixture. A cue biased toward the default on failed ties can mimic agreement. Monitor the magnitude in the grader and account for any additional runtime state before using it for confidence. There is no proof here that a single direction stores the sample size.

## 3. A counterexample for learning the price of doubt

Two worlds can have exactly the same paid observations and a different answer to “Was it worth asking?” Fix the default road, always follow a paid cue, and use a 90% accurate inspector with fair tie cues. Counts below are relative weights out of 40.

| World | Only default works | Only other works | Both work | Neither works |
|---|---:|---:|---:|---:|
| A | 9 | 1 | 21 | 9 |
| B | 19 | 11 | 3 | 7 |

In both worlds the joint counts out of 800 for (agree and arrive, agree and miss, disagree and arrive, disagree and miss) are **372, 92, 228, 108**. Paid arrivals are 75% in both. Skipping succeeds 75% in A and 55% in B. At price 0.10 the net gains are −0.10 and +0.10.

Thus even perfect inspector calibration cannot recover the value of checking from this paid record alone. This example varies the road mixture beyond the ordinary fixed NGI 10 street distribution. Its purpose is to test a limit of generalization. Use identical visible recommendations when reproducing it. Only the grader may see both roads.

## 4. An explicit angular controller

The outer opinion angle $\theta$ is updated only after a paid observation by

$$
\theta' = \theta+\frac{1}{64}\left(H\cos\theta-Z\sin\theta\right).
$$

This is an imposed rotation of the seventh triad relative to an existing outer face. Its expected increment at a fixed state with the assumptions above is proportional to $m((2q-1)\cos\theta-\sin\theta)$. The direction predicted in Section 2 is a zero of that mean update. This argument alone supplies no convergence guarantee for a constant step, changing stream and selective checks.

I used the NGI 10 high-accuracy angular invitation bands. The main policy starts at 30°. When $|\sin\theta|\ge 1/2$ it honors invitations. Below that threshold it still buys one in eight requested checks in expectation. It retains this angle across independent histories while each adviser's score starts fresh. The pilot assumes that the inspector is shared by the two advisers. A change to one stream can therefore alter the other's check schedule. Tests should distinguish this from unintentional modification of the other score.

The empirical ratio of pooled observations and the single moving angle have different purposes. The pooled ratio is a diagnostic calculated afterward. The controller uses only the moving angle and the invitation. The two long-term sums are never inputs.

### Independent numerical pilot

I generated new matched roads from the description in methods.md. The generator selects the four NGI 10 challenge worlds uniformly, interleaves both advisers, has 112–159 visits per adviser, forces four opposing outcomes where appropriate, and hides the switch at visit 56–79. With constant inspector quality inside each block, 24 independent streams ran 128 histories per block at 95%, 70% and 95% quality, in that order. The learner gets no change marker. Inspection cost is 0.10 and each avoidable mistake costs one. The prior NGI 10 bands are provided, so the costs exclude learning those bands.

| Measured quantity | First 95% | 70% | Restored 95% |
|---|---:|---:|---:|
| Quality from pooled paid observations, moving policy | 94.94% | 69.46% | 92.84% |
| Mean checks per history, frozen regions | 16.69 | 16.51 | 16.58 |
| Mean checks per history, moving angle | 13.40 | 3.84 | 10.43 |
| Mean cost, frozen regions | 13.943 | 17.064 | 14.032 |
| Mean cost, moving angle | 14.267 | 15.964 | 14.664 |

Across the full sequence the moving policy saved **0.0479 cost units per history**, with paired standard error 0.0360 over 24 stream means. That is weak evidence for a net saving. It bought 9.22 checks per history versus 16.60, and made 14.04 mistakes versus 13.35. It helped in the weak block and recovered slowly when the inspector improved. When I removed the occasional checks, the policy made **zero purchases in the final block**. It had stopped acquiring evidence.

On a fresh exploratory bank, the same policy saved 0.0442 ± 0.0517 per history. Suppressed-mode probes on any visit at rate 1/128 saved 0.0607 ± 0.0266. Probing strong opinions at rate 1/64 saved 0.0346 ± 0.0195. These schedules differ in who gets inspected and in spending. Treat them as diagnostics. With a continuously strong inspector the main policy cost 0.269 more per history on that follow-up. With a continuously weak inspector it cost 1.261 less than the frozen policy but still more than skipping all checks.

In a separate stress test at 70%, tied cues always followed the original adviser orientation. The main policy's pooled estimate rose to 80.0%. The fair-tie assumption matters. The compact angle cannot reliably tell inspector deterioration from a changed cue mechanism in every environment.

### Seven-triad replay

I used the pinned historical Research 042 modules in a separate stream. Four base faces retain their relative geometry, two inner opinion faces hold scores and streaks, and one outer face holds the inspector calibration angle. The opinion phases use the supplied doubled-cosine encoding. The three panel powers in their registered order recover each signed relative angle. The physical-state replay reads the invitation from the three angular bands. A separate scalar controller uses the score bins and its own numerical angle.

- The two controllers matched **103,738 of 103,738 inspection and route decisions**. I ran 4,096 disconnected updates on all seven triads after each of the 4,146 purchases and one free update after each skip. The maximum observed inspector-angle difference versus the scalar controller was below $2.5\times10^{-15}$ radians.
- The initial trial failed. A zero score sometimes decoded as a tiny negative value, including approximately $-7\times10^{-16}$. That changed the default sign used for inspector agreement. The first differing inspection occurred at zero-based history 3, event 133 of the first block. Treating geometric readings within $10^{-12}$ of zero as zero restored agreement. Set zeroTolerance to 0 in the appendix to reproduce the failure.
- This uses direct access to the participant's default, advice, cue and outcome. It omits the quantized spring link, guard, undo, transport faults and motion costs. I monitored two base gaps. An unchanged gap is insufficient to certify guarded memory. The prototype replaces the provisional vote register. It does not run that register concurrently. No geometry advantage over numbers was observed.

## 5. Next experiment for Codex

1. **Verify the source and instrumentation.** Check the visit 27 caption, the sign convention at zero, and what the quantized forecast reveals about the original default. The observer needs the default before inspection, including near zero. Account for any signal required to recover it. Test with the seventh register separate from the earlier trial mode.
2. **Put the counterexample first.** Randomly withhold a small, declared fraction of intended purchases in simulation. Compare the arrival rates of buying and skipping within a pre-choice context. In A and B the estimated inspection angles should agree. Estimated immediate value should separate. The applied policy must receive only its own road's outcome. Never train on an unobserved road. Record separate costs for missed opportunities, inspections and exploration.
3. **Test whether the information transfers.** Give A and B the same inspector at first. Let A supply paid evidence about quality while B's prior opinion stays fixed. Score whether that evidence improves B's next check choices before B has received new outcomes. Repeat with independent inspectors, swapped identities, a changed adviser, asymmetric ties and a weak or zero default advantage. Evidence from A should help B only when the source of reliability is shared. Require paired single-history comparisons and compare with a matched scalar learner, static learned regions and no inspection. Include an equal-budget arm.
4. **Preserve the architecture.** Use the original relay and full guard in a separate integration pass. Recheck old boundaries, signs, margins, isolated holds, rollback, reading cost and angular travel. Count persistent numbers, phase references, random decisions, paid checks and messages. Keep the native kernel, accepted data, prior experiments, runtime character and public repository unchanged.

My proposed milestone for NGI is useful transfer of one learned property to a second decision without overwriting the second adviser's opinion. Report both the shared-inspector benefit and any harm from pooling unrelated inspectors. If the sharing relationship is supplied as a label, say so. Learning that relationship is a later question.

## Reproduction

The appendix uses Node 24.24.0, the supplied Doubt.html as data and the [pinned Research 042 modules at 9ef7dec](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/9ef7dec6ea3b7a8d7e7f3f67ddd6896697bf69ae/notebook/TriOcta_Lab/web) with their companion geometry JSON. It writes no inputs. All new pilots are independent implementations. The 388-row viewer contains aggregate evidence, not the complete original study.

Input SHA-256 digests

- NGI 10 report `0f1387b4f8bc60277609bf9b3b621ab499e969b940e4ecdde58acb300cba90a6`
- Methods `8c3a48f735811040d4a5fa28234e738c0b1e8d2ceb4f0b4f1ce5ccb46f412db8`
- Doubt.html `71fce8712886d4094cca04a9c7dcf404eda43e41bb7bacf72f2bf55c5fb8a587`

Place this file in a new study directory beside the existing research folders. In a Windows Command Prompt run the following.

```cmd
python -c "from pathlib import Path; s=Path('NGI_11.md').read_text(encoding='utf-8'); Path('pilot11.mjs').write_text(s.split('// BEGIN '+'PILOT11')[1].split('// END '+'PILOT11')[0],encoding='utf-8')"
node pilot11.mjs ..\.. ..\NGI_10_20261225\Doubt.html
```

The log reports cost differences as policy minus frozen regions and paired standard errors across streams. The field ratio is the pooled sum of H divided by the pooled sum of Z. Convert to quality using (1 + ratio)/2. Null indicates an unavailable ratio. A ratio of small totals can be unstable. The enabled field is a diagnostic of the moving angle, including in controls whose actions ignore it. Privileged knows the block reliability. Other policies receive no such input to their decisions.

## Runnable appendix

```javascript
// BEGIN PILOT11
// NGI 11. Node 24.24.0. Read the NGI 10 viewer as data only.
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
const {PI,atan2,sin,cos,abs,sqrt,floor,max}=Math
const rad=PI/180
// Set this to 0 to reproduce the initial roundoff failure.
const zeroTolerance=1e-12
const wrap=t=>atan2(sin(t),cos(t))
const source=readFileSync(process.argv[3],'utf8')
const {live,tests,gain}=JSON.parse(source.match(/^const data=(\{.*\}), \$=id/m)[1])
for(const r of live){
 assert.equal(r.b,r.advice*r.route*(2*r.y-1))
 assert.equal(r.numCheck,r.check);assert.equal(r.numRoute,r.route)
 assert(abs(r.x1-r.numX)<1e-12)
 if(r.world!=='outage'&&r.t>=27&&r.t<=30)
   console.log(r.world,r.t,r.word,r.y,r.tie,r.b,r.x1)
}
for(const p of ['two','learned','combined']){
 const rows=tests.filter(r=>r.condition==='challenge_0.95_free_0.1_'+p)
 assert.equal(rows.length,4)
 console.log('viewer',p,...['paid','errors','penalty'].map(k=>rows.reduce((a,r)=>a+r[k],0)))
}
console.log('rows',live.length,tests.length)
assert.deepEqual(gain.high.map((x,i)=>x>.1?i:-1).filter(i=>i>=0),[0,10,11,12])
assert(!gain.low.some(x=>x>.1))
// Exact counts, units of 1/800. Default road is positive, inspector 9/10.
// Rows give counts per 40 for only default, only opposite, both, neither.
function law([p,n,w,f]){
 return [p*18+w*10,n*2+f*10,n*18+w*10,p*2+f*10]
}
const world1=[9,1,21,9],world2=[19,11,3,7]
assert.deepEqual(law(world1),law(world2))
console.log('identical observed counts',law(world1),'skip success',world1[0]+world1[2],world2[0]+world2[2])
// New experiment. The inspector has a persistent angle across histories.
// Each history resets both adviser scores. Policies share all draws.
const base=PI/6,eta=1/64,L=128,streams=24
const tau=(theta,h,y)=>theta+eta*h*(cos(theta)-(2*y-1)*sin(theta))
const above=(theta,beta)=>abs(sin(theta))>=sin(beta)-1e-12
const methods=['skip','fixed','two','angle','mid','noProbe','yOnly','privileged']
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
const empty=()=>({n:0,ask:0,bad:0,on:0,pH:0,pZ:0,l:0})
function play(tasks,info,m,acc,phys=null){
 const x=[0,0],n=[0,0],s=empty()
 if(phys&&phys.reset)phys.reset()
 for(const task of tasks){
   const {k,a,probe}=task
   if(phys){const z=phys.opinion(k);x[k]=abs(z.x)<zeroTolerance?0:z.x;n[k]=z.n}
   const d=(x[k]>=0?1:-1)*a,w=abs(x[k])
   const wants=phys?phys.invite(k):((n[k]===0&&w<=.20+1e-12)||n[k]>=2)
   const angle=phys?phys.read():info.theta
   const enabled=above(angle,m==='mid'?Math.atan(.65):base)
   let pay=wants
   if(m==='skip')pay=false
   if(m==='two')pay=w<=.32+1e-12||n[k]>=2
   if(m==='privileged')pay=wants&&acc>.8
   if(m==='confident')pay=enabled?wants:(w>.60&&probe<1/64)
   if(m==='sample')pay=enabled?wants:(probe<1/128)
   if(['angle','mid','noProbe','yOnly'].includes(m))
     pay=wants&&(enabled||(m!=='noProbe'&&probe<.125))
   const r=pay?task.cue:d
   // Only Y is fed back to the participant. Mistakes are grader-only.
   const y=task.unique?+(task.good===r):task.tieSuccess,b=a*r*(2*y-1)
   if(pay){
     const h=d*r
     s.pH+=h;s.pZ+=h*(2*y-1)
     const t=m==='yOnly'?angle+eta*((2*y-1)*cos(angle)-sin(angle)):tau(angle,h,y)
     if(phys)phys.write(t)
     else info.theta=t
   }
   n[k]=x[k]*b<-.2-2e-12?(n[k]+1)%4:0
   x[k]=(7*x[k]+b)/8
   s.n++;s.on+=+enabled;s.ask+=+pay;s.bad+=+(task.unique&&!y)
   if(phys)phys.log(pay,r,k,x[k],n[k])
 }
 s.l=s.bad+.1*s.ask
 return s
}
function stream(seed,modes,sequence,skew=false,len=L){
 const rand=rngFor(seed)
 const info=modes.map(()=>({theta:base}))
 return sequence.map(acc=>{
   const rows=modes.map(empty)
   for(let history=0;history<len;history++){
     const tasks=draw(rand,acc,skew)
     for(const [i,m] of modes.entries()){
       const z=play(tasks,info[i],m,acc)
       for(const k in z)rows[i][k]+=z[k]
     }
   }
   return Object.fromEntries(modes.map((m,i)=>[m,rows[i]]))
 })
}
const mean=arr=>arr.reduce((a,b)=>a+b,0)/arr.length
function summarize(tag,sequence,skew=false,seed=13521407,modes=methods){
 const a=Array.from({length:streams},(_,i)=>stream(seed+773*i,modes,sequence,skew))
 for(const m of modes){
   const result=sequence.map((q,j)=>{
     const get=k=>mean(a.map(b=>b[j][m][k]))
     return {loss:get('l')/L,errors:get('bad')/L,asks:get('ask')/L,
       enabled:get('on')/get('n'),ratio:get('pH')/get('pZ'),z:get('pZ')/get('ask')}
   })
   const dif=a.map(b=>mean(b.map(p=>(p[m].l-p.fixed.l)/L)))
   const delta=mean(dif),se=sqrt(mean(dif.map(d=>(d-delta)**2))/(streams-1))
   console.log(tag,m,JSON.stringify({delta,se,result},(k,v)=>typeof v==='number'?+v.toFixed(5):v))
 }
}
summarize('switch',[.95,.70,.95])
summarize('stable',[.95],false,5271097)
summarize('biased',[.70],true,5271097)

// Exploratory follow-up with a new seed and two alternative ways to buy evidence.
const modes=['fixed','angle','sample','confident','skip','privileged']
summarize('follow',[.95,.70,.95],false,28819004,modes)
summarize('hold',[.95],false,81713044,modes)
summarize('weak',[.70],false,81713044,modes)
// Seven settled faces. Four base faces, two scores and one inspector.
// Direct local protocol with no simulated signal loss or granted write.
const faces=[],rho=sqrt(3)/2
for(const row of startRows(6567209,4)){
 const {one,two}=receiverPair({pose:'mirror',clock:'ind'},row)
 faces.push(one,two)
}
faces.pop()
const wait=n=>{for(const f of faces){for(let i=0;i<n;i++)free(f,'Z');assert.equal(f.m,0)}}
function theta(i,j){
 const a=readPanels([faces[i],faces[j]],map)
 assert(a.valid)
 const [u,v,w]=a.powers
 return atan2(sqrt(3)*(v-w),2*u-v-w)
}
function set(i,j,t){P.transform(faces[i],'turn',wrap(t-theta(i,j)))}
function store(k,x,n){
 const v=.5*Math.acos(rho*x)
 set(4+k,1,[v,PI-v,PI+v,2*PI-v][n])
}
const gap=(s,t)=>abs(wrap(s-t))
const old=()=>[theta(0,1),theta(2,3)]
wait(128)
const original=old(),ledger=[],ref={theta:base},real={}
let holds=0,choices=0,maxGap=0,maxOld=0,maxRetention=0
const phys={
 read:()=>theta(6,3),write:t=>set(6,3,t),
 reset:()=>{for(const k of [0,1])store(k,0,0)},
 opinion:k=>{
   const t=theta(4+k,1)
   return {x:max(-1,Math.min(1,cos(2*t)/rho)),n:floor(((t+2*PI)%(2*PI))/(PI/2))}
 },
 invite:k=>{
   const t=theta(4+k,1),half=x=>.5*Math.asin(rho*x)+1e-12
   return gap(t,45*rad)<=half(.20)||gap(t,225*rad)<=half(.60)||gap(t,315*rad)<=half(.60)
 },
 log:(pay,r,k,x,n)=>{
   store(k,x,n)
   const t=theta(6,3)
   if(pay)holds++
   wait(pay?4096:1)
   maxRetention=max(maxRetention,gap(theta(6,3),t))
   old().forEach((z,i)=>maxOld=max(maxOld,gap(z,original[i])))
   ledger.push([+pay,r,theta(6,3)])
 }
}
phys.write(base)
const drawLive=rngFor(493811)
for(const acc of [.95,.7,.95])for(let i=0;i<L;i++){
 const tasks=draw(drawLive,acc),expected=[]
 // Scalar replay of this stream with every action and angle observed.
 const spy={read:()=>ref.theta,write:t=>{ref.theta=t}}
 {
   const X=[0,0],N=[0,0]
   for(const {a,k,probe,unique,tieSuccess,cue,good} of tasks){
     const eligible=(N[k]===0&&abs(X[k])<=.2+1e-12)||N[k]>=2
     const pay=eligible&&(above(spy.read(),base)||probe<.125)
     const d=a*(X[k]>=0?1:-1),r=pay?cue:d
     const y=unique?+(r===good):tieSuccess,b=a*r*(2*y-1)
     if(pay)spy.write(tau(spy.read(),d*r,y))
     N[k]=X[k]*b<-.2-2e-12?(N[k]+1)%4:0
     X[k]=(7*X[k]+b)/8
     expected.push([+pay,r,ref.theta])
   }
 }
 ledger.length=0
 play(tasks,real,'angle',acc,phys)
 for(const [j,[pay,r,t]] of expected.entries()){
   const z=ledger[j]
   assert.equal(z[0],pay,'inspection, history '+i+', event '+j);assert.equal(z[1],r)
   choices++;maxGap=max(maxGap,gap(t,z[2]))
 }
}
console.log({choices,holds,maxGap,maxOld,maxRetention})
assert(maxGap<1e-8&&maxOld<1e-8&&maxRetention<1e-8)
// END PILOT11
```
