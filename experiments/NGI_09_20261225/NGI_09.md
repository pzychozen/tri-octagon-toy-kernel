# NGI 09 · When should the clock check again?

**Research handoff for Hilmir and Codex · 25 December 2026**

A perfect echo can repeat a bad lesson. The next question for Ryuki is whether a consequence she can observe independently can change how she responds to one source while preserving what she learned from another.

## Start here, Codex

Please keep this study local and separate from the accepted kernel, Lab, previous evidence, runtime identity and training. Reproduce the pilot in the appendix first. Then make one controlled extension of NGI 08.

1. **Separate delivery, feasibility and usefulness.** Keep the NGI 08 feasibility check followed by confirmation as the write guard. Evaluate the new learner in parallel, with no authority to override that guard. Record what was sent, what arrived, whether an edit would be safe and whether it would serve the task as four separate grader fields.
2. **Give the clock an observable consequence.** Try a small simulated navigation task with two labelled advice sources and two possible routes. A source recommends changing route or staying. Give both sources perfectly transmitted instructions. Secretly change which source is dependable. Let the learner see only a delayed observation of the chosen route, such as whether it reached the destination within budget. Reserve the alternative outcome for the grader. Include cases where both routes succeed or both fail. An echo verifies delivery. An independent check inspects the environment and costs time. Log these separately.
3. **Try to disprove a learning effect.** Compare always check, uncertainty alone, occasional random checks, regularly spaced checks at equal cost, two numerical scores, a single pooled score and shuffled source labels. Pair histories using the same underlying world, traffic and costs. Include unchanged worlds, a single hidden reversal at different times, changes back and conflicting advice. Freeze the policies before the fresh bank. Then vary delivery errors independently of adviser reliability. A source with poor transmission can still give good advice.
4. **Account for every stored quantity.** The pilot uses the two local relative phases of four triads. NGI 06–08 already use their state. Identify the actual free coordinates before attempting coexistence. Test each update against the learned edges, protected responses, margins, undo and 4,096-update holds. If no suitable coordinates are available, report the interference and price a separate pair openly. Keep explicit controller logic and counters in the inventory.
5. **Report failures first.** Show lost protected signs and guards, substituted writes, wrong accepts, wrong refusals, paid checks, updates and recovery after a change. Report errors per opportunity and per unchecked decision. Compare cumulative cost and time to recovery on paired histories, with uncertainty calculated over histories. Preserve the no-change cost. Treat a cheaper policy with more damage as a tradeoff.

The first milestone is a change in decisions on fresh, unannounced reversals using evidence available to the participant, with the other source preserved. A tie with a numerical learner would support a geometric representation. Any claim of an efficiency or learning advantage needs a separate comparison. Leave the optional panel study below for later if it distracts from this test.

## What the NGI 08 scores imply

Hilmir supplied the NGI 08 report and interactive viewer. I checked their aggregate arithmetic and the viewer's embedded records. The full participant code and 399-file reproduction were outside this review.

Let V count edits that passed their output checks, F failed edits, C confirmations, U utility and S substituted messages among the V edits. Under the reported scoring rule,

$$
U=(V-S)-12S-30F-0.20C,\qquad S=\frac{V-30F-0.20C-U}{13}.
$$

| Policy on 8,192 requests | Exact edits | Substituted edits that passed | Failed edits | Confirmations | Utility |
|---|---:|---:|---:|---:|---:|
| Trust any usable packet | 2,239 | 422 | 112 | 0 | −6,185.0 |
| Confirm every usable packet | 2,210 | 0 | 0 | 7,586 | 692.8 |
| Feasibility, then confirmation | 2,210 | 0 | 0 | 2,743 | 1,661.4 |
| Learned policy | 2,212 | 31 | 15 | 1,826 | 1,024.8 |
| Learned with extra margin | 2,211 | 25 | 12 | 1,679 | 1,215.2 |

The learned policy's 33 additional passing edits break down into a net two exact edits and 31 substitutions. These totals compare evolving histories. They cannot identify which individual decisions changed. Confirm against the event logs before treating this reconstruction as an event audit. The comparison assumes the reliable reply and final permission used in that experiment.

## Pilot A · Updating one opinion while keeping another

I used the historical Research 042 JavaScript modules and two mirrored pairs, four triads in all. Each pair supplies three local panel powers. Read its relative bearing as

$$
\theta=\operatorname{atan2}\!\left(\sqrt3(P_B-P_C),\ 2P_A-P_B-P_C\right).
$$

Call the bearings $a,b$. Give each source a fixed public address $s\in\{+1,-1\}$. Encode its score as $x_s=\cos(a+s b)$, with estimated probability $p_s=(1+x_s)/2$. Start at $a=\pi/2$, $b=0$. Both estimates begin at one half.

After an independent outcome $y\in\{-1,+1\}$, choose a learning rate $\eta=1/8$. With wrap denoting the principal signed angle, apply

$$
\begin{aligned}
q&=(1-\eta)x_s+\eta y,\\
d&=\operatorname{wrap}(\arccos q-(a+s b)),\\
a'&=a+d/2,\qquad b'=b+s d/2.
\end{aligned}
$$

The selected combination advances by $d$. The other satisfies $a'-s b'=a-s b$ modulo a turn. Thus two rotations implement a selective update without changing the other score in exact arithmetic. Each rotation acts on one face of its pair. The controller reads both local bearings and applies both turns centrally. This pilot requires that access. It exercises no inter-clock transmission or simultaneous NGI 08 edit.

The scalar equivalent is an exponential moving average for each source. The historical accumulators stay at zero in mode Z. The explicit learning rule carries out the averaging through the phases. Free dynamics alone do not implement the rule.

### Experiment and costs

The simulator generates a desirable-change bit. A correct choice costs zero and a wrong choice costs one. An independent check costs 0.20 and resolves the current choice perfectly. Keep below $p=0.20$, change above $p=0.80$, check in between. An extra audit samples one eighth of otherwise decisive opportunities in expectation. The learner waits four free updates before using the outcome. The delayed-feedback condition is privileged because it receives a free label even after declining. The other learners receive evidence only when they pay for a check. All feedback is synthetic.

Each source starts with a probability from 0.05, 0.50 and 0.95 that the proposed change is desirable. I crossed all nine combinations with 64 starts each. Both sources appear once in random order per round. After 64 rounds each probability becomes its complement for a further 64 rounds. Neutral sources stay neutral. The switch is hidden. Each policy faces 147,456 opportunities over 576 histories. These costs differ from NGI 08's edit utility.

| Policy | Paid checks | Wrong choices | Of which wrong accepts | Cost per opportunity |
|---|---:|---:|---:|---:|
| Always accept | 0 | 73,658 | 73,658 | 0.4995 |
| Check only when uncertain | 42,345 | 55,327 | 27,862 | 0.4326 |
| Add random audits | 72,056 | 12,700 | 6,488 | 0.1839 |
| Always check | 147,456 | 0 | 0 | 0.2000 |
| Free delayed feedback on every choice | 66,723 | 5,566 | 2,783 | 0.1282 |

Audits reduced the defined average cost versus always checking while permitting 12,700 mistakes. At this error price the break-even check price for those two fixed policies is $12700/(147456-72056)\approx0.1684$. With more expensive mistakes, always checking can win. The paid audit policy is a research comparison only.

Across the three adaptive policies the geometric and two-scalar versions disagreed on **0 of 442,368 choices**. The largest observed score discrepancy was $9.0\times10^{-15}$ rounded up. The largest immediate change to the other score was below $1.4\times10^{-15}$. All 3,456 holds of 4,096 free updates preserved both scores to within $7\times10^{-15}$ in this run. Those are floating-point observations on settled states.

### Paired test with a single source changing

On 576 fresh histories I paired otherwise identical worlds. A hidden switch time was selected uniformly from rounds indexed 48 through 80. In one world only source + changed reliability. The comparison below takes the 384 histories in which that source had probability 0.05 or 0.95. The other source received exactly the same evidence in both worlds. A check resolves its own request, so every denominator includes checked requests.

| Source + after switch time | Opportunities | Errors with uncertainty alone | Errors with audits | Checks with audits |
|---|---:|---:|---:|---:|
| Unchanged, first 16 | 6,144 | 300 | 261 | 790 |
| Changed, first 16 | 6,144 | 5,846 | 2,975 | 2,792 |
| Unchanged, next 32 | 12,288 | 631 | 548 | 1,586 |
| Changed, next 32 | 12,288 | 11,641 | 1,383 | 3,479 |

In the last row the error rates were **94.7% and 11.3%**. Among the 8,809 unchecked audit-policy decisions the error rate was 15.7%. Recovery was slow in the first 16. In the unchanged world the cost in the next 32 rose from 0.0514 to 0.0704 with audits. The unaffected source made the same decision across worlds in **147,456 of 147,456 comparisons**, pooling both policies and all 576 histories.

Why the failure persists is simple. Once the estimate leaves the checking interval, an uncertainty-only learner with no other evidence leaves its score unchanged. A silent change in the world cannot change its mind. An occasional independent observation breaks that loop. Asking the same mistaken adviser to repeat its message cannot do that.

## Pilot B · Can the three durations identify the panel order?

This is an optional communication diagnostic. It uses recorded duration triples from the viewer. The new pairings and label permutations were constructed offline.

For the viewer's sign convention, compute

$$
\widehat T=\frac23(D_A+D_B+D_C),\qquad
\psi=\operatorname{atan2}\left(\sqrt3(D_C-D_B),D_B+D_C-2D_A\right).
$$

The sum survives every panel permutation. A cyclic shift rotates the angle by 120° in one direction or the other. Exchanging B and C reverses its sign. For an unrestricted unknown phase a single unlabelled triple cannot distinguish all six interpretations. Reject vanishing harmonics and require an angular error bound for weak ones.

I matched the period and signed phase fields in all 44 recorded triples. The largest error from the intended signed phase was 1.140° rounded up. The viewer's 352 reply settings include 44 wrong grants for literal repetition and zero for the distinct convention. This is a subset of the report's live experiments.

**Simple reference.** Take a known 28.8° sweep and select the permutation that puts its angle within 15° of the reference. With a fixed order, all 264 message/order cases recovered the original triple. If the order changed after that reference, all 1,320 changed-order cases missed by more than 2°. A calibration is only good while the order holds.

**A second sweep tied to the message.** Suppose the first signed phase is $\phi$ and the transmitter can present a second phase $2\phi+\beta$ without erasing the first. This would require an explicit additional operation, for example squaring a normalized local complex harmonic and turning it by $\beta$. A fixed unknown panel ordering acts as $\psi=\sigma\phi+\alpha$ with $\sigma=\pm1$ and $\alpha\in\{0,120°,240°\}$. Then

$$
\operatorname{wrap}(\psi_2-2\psi_1)=\operatorname{wrap}(\sigma\beta-\alpha).
$$

The message cancels. At $\beta=30°$ the six remaining possibilities are 60° apart. At the viewer's available $28.8°$ the minimum spacing is 57.6°. A combined angular error $2|e_1|+|e_2|<28.8°$ suffices to select the nearest ideal interpretation under a fixed ordering. The replay uses a stricter 5° acceptance threshold and tries all six inverse orderings.

| Offline check | Result |
|---|---:|
| Recorded phases with an available second sweep | 38 of 44 |
| Correct recovery under fixed ordering | 228 of 228 |
| Largest accepted residual for fixed ordering | 2.293° rounded up |
| Cases that passed despite changing order between sweeps | 474 of 1,140 |
| Passed with first phase wrong by more than 2° | 468 of 1,140 |

This identity can help recover a stable unknown wiring. The changed-order result rules out using it alone to authorize an edit. In a later live test, measure the cost of the second triple, drift, phase disturbance, weak amplitudes, shifts between sweeps and independent grant corruption. Compare to a known reference at equal sweep cost. Keep the duration protocol separate from the three-opening reply protocol.

## Reproduction

The appendix uses Node 24.24.0, the [Research 042 Lab source at 9ef7dec](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/9ef7dec6ea3b7a8d7e7f3f67ddd6896697bf69ae/notebook/TriOcta_Lab/web), its sibling geometry JSON and the supplied NGI 08 viewer. I ran it against the imported modules retrieved from this revision. The embedded table values come from the supplied report. The viewer is read as text. The pilot runs independently of the NGI 08 simulator.

Inputs for comparison

- Original NGI 08 report SHA-256 `4434c47396b1624b843c1ff1351bc124014a009e107a071ec51cd7471daea2b0`
- [Bundled NGI 08 report](../NGI_08_20261225/README.md) with the updated Lab link, SHA-256 `90487118a7abc73bd91cb7c2614661c52d0dcbc5d47f1f2ce2148bdffa4a634b`
- Return_trip.html SHA-256 `e240dbd5d739d838090d1dbef2c856daca795c4788329e6397a0725d577a9d92`

From a new study folder adjacent to the previous runs and the trusted toy checkout, put this document in that folder and run the following in Command Prompt. The first command extracts the appendix.

```cmd
python -c "from pathlib import Path; s=Path('NGI_09.md').read_text(encoding='utf-8'); Path('pilot09.mjs').write_text(s.split('// BEGIN '+'PILOT09')[1].split('// END '+'PILOT09')[0],encoding='utf-8')"
node pilot09.mjs ..\.. ..\NGI_08_20261225\Return_trip.html
```

The output labels delayed, askOnly and audit refer to free feedback, uncertainty alone and occasional independent checks. Logs use wrong for the count of wrong terminal choices. A zero choice purchases a check. The cost calculation charges each check once. The policy comparison uses a numerical tolerance of $10^{-12}$ at the decision boundaries.

## Runnable appendix

```javascript
// BEGIN PILOT09
// NGI 09. Supply a trusted toy checkout and NGI 08 Return_trip.html.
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
const {PI,atan2,sin,cos,acos,min,max,abs,sqrt}=Math,D=PI/180
const wrap=t=>atan2(sin(t),cos(t)),gap=(x,y)=>abs(wrap(x-y))
const html=readFileSync(process.argv[3],'utf8')
const data=JSON.parse(html.match(/^const data=(.*)$/m)[1])
const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
const perm=(x,p)=>p.map(k=>x[k])
const phi=([a,b,c])=>atan2(sqrt(3)*(c-b),b+c-2*a)
const period=([a,b,c])=>2*(a+b+c)/3
const tri=Object.entries(data.turns).map(([i,t])=>({j:+i,v:t.counts,truth:+i*7.2*D,record:t}))
let total=0,literal=0,different=0
for(const [i,rows] of Object.entries(data.fixed))for(const [k,row] of rows.entries()){
 total++
 if(row.grant&&row.heard!==abs(+i)){if(k<4)literal++;else different++}
}
for(const {v,record} of tri){
 assert(abs(period(v)-record.T)<1e-12)
 assert(gap(phi(v),2*record.k*record.sign*D)<1e-10)
}
// Reconstruct the NGI 08 categories from its reported utility ledger.
for(const [name,v,f,c,u] of [['trust',2661,112,0,-6185],['all',2210,0,7586,692.8],
   ['screen',2210,0,2743,1661.4],['learn',2243,15,1826,1024.8],['margin',2236,12,1679,1215.2]]){
 const sub=Math.round((v-30*f-.2*c-u)/13)
 assert(Math.abs(v-13*sub-30*f-.2*c-u)<1e-8)
 console.log('ledger',name,{exact:v-sub,substituted:sub,failures:f})
}
const reference=data.turns['4'].counts,ref=4*7.2*D
function order(x){
 const a=perms.map(p=>[gap(phi(perm(x,p)),ref)/D,p]).sort((l,r)=>l[0]-r[0])
 return a[0][0]<15?a[0][1]:null
}
const result={stable:0,uncalibratedBad:0,switched:0,switchedBad:0,periodError:0,maxPhaseError:0}
for(const x of tri)for(const p of perms){
 const f=order(perm(reference,p))
 assert(!!f)
 const shuffled=perm(x.v,p)
 const correct=perm(shuffled,f)
 assert.deepEqual(correct,x.v)
 result.stable++
 result.periodError=max(result.periodError,abs(period(shuffled)-157.5))
 result.maxPhaseError=max(result.maxPhaseError,gap(phi(correct),x.truth)/D)
 result.uncalibratedBad+=+(gap(phi(shuffled),x.truth)>2*D)
 for(const p2 of perms)if(p2!==p){
   result.switched++
   result.switchedBad+=+(gap(phi(perm(perm(x.v,p2),f)),x.truth)>2*D)
 }
}
// Second diagnostic. Match two recorded sweeps with a known phase relation.
// This is offline pairing. The physical generator was not supplied.
const dual={pairs:0,stable:0,residualMax:0,changed:0,falseSafe:0,wrongPass:0}
for(const x of tri){
 const j=Math.round(wrap(2*x.truth+ref)/(7.2*D))
 const y=data.turns[j]
 if(!y)continue
 dual.pairs++
 const test=(a,b)=>perms.map(p=>{
  const t=phi(perm(a,p)),u=phi(perm(b,p))
  return {p,t,r:gap(u,2*t+ref)/D}
 }).sort((q,r)=>q.r-r.r)
 for(const p of perms){
   const a=perm(x.v,p)
   const [best,next]=test(a,perm(y.counts,p))
   assert(best.r<5&&next.r>45)
   assert.deepEqual(perm(a,best.p),x.v)
   dual.stable++;dual.residualMax=max(dual.residualMax,best.r)
   for(const p2 of perms)if(p2!==p){
     const [candidate]=test(a,perm(y.counts,p2))
     dual.changed++
     if(candidate.r<5){dual.falseSafe++;dual.wrongPass+=+(gap(candidate.t,x.truth)>2*D)}
   }
 }
}
console.log({turns:tri.length,total,literal,different,result,dual})
// Independent outcome experiment. The apparatus here is separate from 08's
// edit learner. No resource is presumed available inside the earlier clock.
function angle(pair){
 const observation=readPanels(pair,map)
 assert(observation.valid)
 const [a,b,c]=observation.powers
 return atan2(sqrt(3)*(b-c),2*a-b-c)
}
function move(pair,d){P.transform(pair[0],'turn',d)}
function tick(pair,n){
 for(const f of pair){
   for(let t=0;t<n;t++)free(f,'Z')
   assert.equal(f.m,0)
 }
}
function newPair(row,at){
 const {one,two}=receiverPair({pose:'mirror',clock:'ind'},row)
 const c=[one,two]
 tick(c,128);move(c,wrap(at-angle(c)))
 return c
}
const clip=x=>min(1,max(-1,x)),eta=1/8
function learner(u,v){
 const a=newPair(u,PI/2),b=newPair(v,0)
 const theta=s=>wrap(angle(a)+s*angle(b))
 const read=s=>cos(theta(s))
 const wait=n=>{tick(a,n);tick(b,n)}
 function learn(s,outcome){
   const z=theta(s),target=(1-eta)*cos(z)+eta*outcome
   const delta=wrap(acos(clip(target))-z)
   move(a,delta/2);move(b,s*delta/2)
 }
 return {read,wait,learn}
}
const action=x=>x>.6+1e-12?1:x<-.6-1e-12?-1:0 // +1 accept, -1 keep, 0 check
const rates=[.05,.5,.95],n=64,N=9*n,init=startRows(98013,N*2)
const blank=()=>({n:0,ask:0,wrong:0,wrongAccept:0,sq:0})
const records={}
function score(policy,group,choice,y,p){
 const t=(records[policy]??={})[group]??=blank()
 t.n++;t.ask+=+(choice===0);t.wrong+=+(choice!==0&&choice!==y)
 t.wrongAccept+=+(choice===1&&y!==1)
 t.sq+=(p-(y===1?1:0))**2
}
let otherError=0,numError=0,policyDifferences=0,maxHold=0,retained=0
for(let h=0;h<N;h++){
 const r=rngFor(918721+h*11),prior=[rates[Math.floor(h/n)%3],rates[Math.floor(h/n/3)]]
 const initPair=()=>learner(init[2*h],init[2*h+1])
 const models={delayed:initPair(),askOnly:initPair(),audit:initPair()}
 const scalar={delayed:[0,0],askOnly:[0,0],audit:[0,0]}
 for(let stage=0;stage<2;stage++){
   for(let round=0;round<64;round++){
     const first=+(r()<.5)
     for(const k of [first,1-first]){
       const s=k===0?1:-1,extra=r()<.125
       const group=(stage?'after':'before')+(round<16?'Early':'Late')
       // All policies see the same signed source tag. No outcomes yet.
       const pending={}
       for(const [policy,m] of Object.entries(models)){
         const x=m.read(s)
         let choice=action(x)
         if(policy==='audit'&&extra)choice=0
         pending[policy]={x,choice}
       }
       for(const [policy,values] of Object.entries(scalar)){
         numError=max(numError,abs(values[k]-pending[policy].x))
         const pred=policy==='audit'&&extra?0:action(values[k])
         policyDifferences+=+(pred!==pending[policy].choice)
       }
       // External hidden consequence. It describes whether this proposed
       // reversal was desirable even if the policy held or declined.
       const y=r()<(stage?1-prior[k]:prior[k])?1:-1
       for(const [policy,m] of Object.entries(models)){
          const {choice,x}=pending[policy]
          for(const g of ['all',group])score(policy,g,choice,y,(1+x)/2)
          m.wait(4)
          const other=m.read(-s)
          if(policy==='delayed'||choice===0){
            m.learn(s,y)
            scalar[policy][k]=(1-eta)*scalar[policy][k]+eta*y
          }
          otherError=max(otherError,abs(other-m.read(-s)))
       }
       for(const g of ['all',group]){
         score('alwaysAsk',g,0,y,.5);score('alwaysTrust',g,1,y,1)
       }
     }
   }
   for(const m of Object.values(models)){
     const prev=[m.read(1),m.read(-1)]
     m.wait(4096)
     const loss=max(abs(m.read(1)-prev[0]),abs(m.read(-1)-prev[1]))
     maxHold=max(maxHold,loss);retained+=+(loss<1e-9)
   }
 }
}
for(const [policy,groups] of Object.entries(records))for(const [group,t] of Object.entries(groups)){
 if(!['all','afterEarly','afterLate'].includes(group))continue
 if(!['delayed','askOnly','audit'].includes(policy)&&group!=='all')continue
 const cost=(t.wrong+.2*t.ask)/t.n
 console.log(policy,group,JSON.stringify({...t,cost,brier:t.sq/t.n}))
}
console.log({otherError,numError,policyDifferences,maxHold,retained})

// Paired control with new seeds. Only source + may switch, time hidden.
// Both worlds see the same draws. The minus stream stays identical.
const counter={}
let divergences=0,compared=0,maxGap=0
const start=startRows(711042,2*N)
for(let h=0;h<N;h++){
 const rand=rngFor(4133697+h),at=48+Math.floor(33*rand())
 const prior=[rates[Math.floor(h/n)%3],rates[Math.floor(h/n/3)]]
 const make=()=>learner(start[2*h],start[2*h+1])
 const worlds={askOnly:[make(),make()],audit:[make(),make()]}
 for(let t=0;t<128;t++){
   const first=+(rand()<.5)
   for(const k of [first,1-first]){
     const s=k===0?1:-1,extra=rand()<.125
     const u=rand()
     for(const [policy,twins] of Object.entries(worlds)){
       const xs=twins.map(m=>m.read(s))
       const a=xs.map(x=>policy==='audit'&&extra?0:action(x))
       if(k===1){
         compared++
         divergences+=+(a[0]!==a[1])
         maxGap=max(maxGap,abs(xs[0]-xs[1]))
       }
       for(const w of [0,1]){
         const m=twins[w],flip=w===1&&k===0&&t>=at
         const y=u<(flip?1-prior[k]:prior[k])?1:-1
         if(k===0&&prior[0]!==.5&&t>=at&&t<at+48){
           const key=policy+(w?'_changed':'_stationary')+(t-at<16?'_first16':'_next32')
           const row=counter[key]??=blank()
           row.n++;row.ask+=+(a[w]===0);row.wrong+=+(a[w]!==0&&a[w]!==y)
         }
         m.wait(4)
         if(a[w]===0)m.learn(s,y)
       }
     }
   }
 }
}
console.log({compared,divergences,maxGap})
for(const [key,{n,ask,wrong}] of Object.entries(counter))
 console.log(key,{n,ask,wrong,cost:(wrong+.2*ask)/n})
assert(policyDifferences===0&&divergences===0&&maxHold<1e-9&&maxGap<1e-9)
// END PILOT09
```
