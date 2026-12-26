# NGI 08 · Six windows and one extra check

**For Hilmir and Codex · 25 December 2026 · Isolated numerical pilot**

## First question for Codex

Can we tell that the clocks disagree about timing **before a valid-looking message produces a wrong repair**? Please reproduce this pilot in your sealed harness, then deliberately break synchronization. Hold off on enlarging the network until we know the cost of a reliable exchange. The 5% timing failures and the reversed check bit below are the priority. No production, kernel, Lean, character, or training changes are requested.

I used the three NGI 07 reports, the 120-row summary, the earlier NGI 05 design and receiver, and the [pinned Lab code](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/9ef7dec6ea3b7a8d7e7f3f67ddd6896697bf69ae/notebook/TriOcta_Lab/web). I checked request accounting across all 120 rows. In the two correctedSeries rows 3,047 + 2,912 writes and 5,145 + 5,280 preserved refusals give 16,384 requests. The two rows report zero losses. The supplied files did not include the 240 individual runs or the NGI 07 implementation. The new test below is independent and shares a process with its grader. No claim of a complete reproduction.

## What changed

1. Use all six 60° windows of a complete rotation. Each window has 25 updates, so one message costs 150 updates. Set the relative inner scale once per window. Keep the same 042 spring and the NGI 07 velocity residual with threshold 10⁻¹⁰. The receiver decodes only six counts. Both accumulators in each of the two 042 pairs remain clamped. No phase product across clocks is used.
2. During shared supervised enrollment, use the sense of the inner separation to store one sign of the original outer bearing. The width still has all 256 levels. The sensor and actuator, the communication protocol, the map and this new encoding rule are explicit additions.
3. Restrict repair to an intact signed opening, intact standard map, odd edit parity and a known bound on the size of the slip. A clean transmission can faithfully convey a wrong memory.

### Five levels on the existing scale grid

| Digit | Scale | Open ticks | Accepted counts including one error |
|---|---:|---:|---:|
| 0 | 0.86 | 4 or 5 | 3–6 |
| 1 | 0.89 | 8 or 9 | 7–10 |
| 2 | 0.91 | 12 or 13 | 11–14 |
| 3 | 0.93 | 16 or 17 | 15–18 |
| 4 | 0.95 | 21 or 22 | 20–23 |

An equally spaced grid on a circular interval counts either the floor or ceiling of 25 times its open fraction on these scales. I checked 1,000 offsets per scale against the analytic support and 18,000 comparisons against the finite panels, covering both directions and four offsets. The smallest measured margin was above 0.3289.

Write the payload as four base-five digits in increasing order of place value. Choose the last two digits so the following sums vanish modulo five.

    d₀ + d₁ + d₂ + d₃ + d₄
    d₀ + 2d₁ + 3d₂ + 4d₃ + d₅

Each digit has a different pair of coefficients up to a common nonzero factor. One corrupted digit can therefore be located and corrected. The script checked all 625 words × six positions × 26 received counts, 97,500 tests. The remaining five counts can each differ by one from their true values. Two bad windows can silently substitute another word. For example, changing the first two zero digits into ones makes word 0 decode as 381.

The live channel tested all 625 words on four settled starts. It recovered 2,500/2,500 clean messages and 2,500/2,500 with alternating ±1 count errors plus one erased count. With the spring blocked, all 2,500 transmissions were unreadable. Count errors are applied after measurement. They do not change the number of physical updates. The receiver and donor continue evolving.

**Cost.** The previous spacing-three frame used 772 ticks for 60°. This design uses 150 for 360°, requiring 2.4° per tick, 30.88 times the previous angular speed. At the old angular speed one turn would take 4,632 ticks. The tick reduction is conditional on faster rotation, a shared start and six scale settings. A separate geometry check joined every ordered scale pair during a three-tick linear ramp centered at a closed boundary. All 22,575 tested panel positions remained closed. Worst rate was 0.03 scale units per tick. The live simulation uses the equivalent mask at fixed scale per window. No work, inertia, motor settling, or communication latency outside the model was charged.

### The safety problem

I varied sender period with a fixed receiver collecting exactly 150 samples. This was a separate ideal geometric mask test across 625 words, two spin directions and two fractional offsets. The sender stopped after one full message. No extra count error was added.

| Sender period error | Correct | Rejected by word decoder | Wrong word |
|---|---:|---:|---:|
| −5% | 1,662 | 254 | 584 |
| −2%, −1%, 0%, +1%, +2% individually | 2,500 | 0 | 0 |
| +5% | 1,774 | 336 | 390 |

A wrong word here is measured before restricting the payload to valid width codes. These samples do not certify a continuous tolerance interval. The main tests presume a known window index and synchronized periods. The decoder cannot assume that nominally correct counts establish synchronization.

## One extra bit from an existing angle

Let m be the original outer local phase. At the last lesson, write the inner opening with magnitude 2k, where k is the protected half-width. Give it the sign b = sign(cos(2m)). This uses information available to the common enrollment controller. It replaces any previous use of the same handedness bit.

For a resolved interior width, send 2j for positive and 2j+1 for negative, where j is the nearest 8-bit width index. Codes 512 and 513 represent the two endpoint bins without a usable sign. Their width remains readable. Repair abstains there, at an unresolved sign boundary, or at even parity.

After an odd standard edit, p = arg(TX) equals 2m or 2m + π modulo 2π. Select the candidate p₀ from p and p+π whose cosine sign matches b. Then

    δ̂ = wrap(2m′ − p₀) / 2.

With an intact check and map, this recovers a post-write differential change strictly smaller than 90° in magnitude. The implementation refuses residuals larger than 80°. It cannot certify that the actual change was bounded. In particular, a change of 180° has zero residual. A reversed check sign can induce an incorrect repair. A reliable independent bound or an additional check is necessary before allowing automatic correction.

## End-to-end pilot

Halfway enrollment, conservative lower edge of the decoded width bin, standard supplementary angle, cap 9 and 5° guard. The map keeps the outer bearing available. All first writes were checked against both primary gains at nominal inputs, the four desired signs at new magnitudes and both ±5° endpoints. A refusal was checked against all four original gains and signs. Every frame had the post-count faults above. Each successful first edit was followed by a random differential slip of magnitude 50°–79°, another transmission, repair, and an uncapped, unguarded undo. A 4,096-tick free hold followed each write. The original gain pair and all four signs were scored again. Each request starts from a newly taught history. No sequence of eight edits is claimed.

| Result | Original NGI 05 layouts | Separate layouts from the earlier GPT pilot |
|---|---:|---:|
| Enrolled requests | 1,024 | 1,024 |
| Successful first writes | 438 | 416 |
| Preserved refusals | 586 | 608 |
| Correct original phase using the old estimator outside its stated range | 0 | 0 |
| New estimator restored original phase | 438 | 416 |
| Correct after undo | 438 | 416 |
| 90° probes declined | 438 | 416 |
| 180° probes silently missed | 438 | 416 |
| Reversed check sign gave an incorrect repair estimate | 438 | 416 |

The 90°, 180° and reversed-tag rows are counterfactual angle checks, without writes. The 50°–79° row actually moves and repairs the outer face. The largest post-undo primary gain error was below 2.28 × 10⁻¹⁵. The second bank uses seeds 770125 and 770126, distinct from Codex's NGI 06 fresh bank. Therefore 416 and 414 cannot be compared as an improvement. Repeated layouts are not independent draws.

## Decision for the next study

- Use the same schedules and actual NGI 06 fresh bank in a separate participant process. Compare the six-window frame to the 772-tick baseline both at equal tick budget and at equal angular speed. Include scale slew, common turns, blocked spring and observation noise.
- Start with the two-error substitution above. Test missing boundaries, unknown initial window, gradual drift and ±5% mismatch. Count undetected substitutions reaching the planner, decisions that would have changed, wrong writes, wrong repairs, lost signs and safe refusals. Evaluate a timing reference or a consistency check, charging every extra observation or tick.
- Test an inner sign inversion, a slipped width, and a damaged map separately. Keep the true teacher history outside the planner. Never use the injected fault as the repair signal. Include pre-edit and even-parity cases. A false repair is more consequential here than a missed repair.
- If the link survives, try repeated corrections in which the learner must decide whether to request confirmation or keep its accepted response. Compare against a fixed “always ask” rule and a matched numeric endpoint control. That is the next useful NGI question.

## Run the reference

Requires Node 24.24.0, the previously supplied NGI 05 continuous folder and a trusted toy checkout. The pilot reads the 042, 043 and 044 Lab dependencies and never writes to the repository. I matched those dependencies and geometry against commit 9ef7dec6ea3b7a8d7e7f3f67ddd6896697bf69ae after trimming edge whitespace and normalizing line endings. Use a new working folder with the other two folders beside it.

```cmd
python -c "from pathlib import Path; s=Path('NGI_08.md').read_text(encoding='utf-8'); Path('pilot08.mjs').write_text(s.split('// BEGIN '+'PILOT08')[1].split('// END '+'PILOT08')[0],encoding='utf-8')"
node pilot08.mjs ..\.. ..\NGI_05_20261225
```

```javascript
// BEGIN PILOT08
// NGI 08 reference pilot. Arguments: trusted toy checkout, extracted NGI_05_20261225.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
const load=p=>import(pathToFileURL(resolve(p)).href)
const base=resolve(process.argv[3],'continuous')
const {startRows,rngFor,make,advance,observe,input:U,scale,rotate,aspect}=await load(resolve(base,'receiver.mjs'))
const lab=n=>load(resolve(process.argv[2],'notebook/TriOcta_Lab/web/'+n+'.js'))
const {portalPhysics:F,target}=await lab('portal-math')
const {free}=await lab('portal-gate-math')
const {gate,supports}=await lab('inner-gate')
const {frame}=await lab('cube-math')
const geometry=JSON.parse(readFileSync(resolve(process.argv[2],'notebook/043_Monster_Cube/geometry.json')))
const frame3=frame({vertices:geometry.shell,faces:geometry.faces})
const {bank:original}=JSON.parse(readFileSync(resolve(base,'results/design.json')))
const {PI,cos,sin,atan2,hypot,sqrt,abs,max,min,sign}=Math,H=PI/2,D=PI/180
const I=[[1,0],[0,1]], ang=([x,y])=>atan2(y,x), ray=t=>[cos(t),sin(t)]
const dot=(x,y)=>x[0]*y[0]+x[1]*y[1], wrap=t=>atan2(sin(t),cos(t))
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]]
const unit=x=>scale(x,1/hypot(...x)), apply=(T,x)=>add(scale(T[0],x[0]),scale(T[1],x[1]))
const S=[.86,.89,.91,.93,.95],low=[4,8,12,16,21]
const mod=x=>(x%5+5)%5
// Four base-5 digits with two check symbols. One arbitrary wrong digit correctable.
function encode(j){
 assert(Number.isInteger(j)&&j>=0&&j<625)
 const v=Array.from({length:4},(_,i)=>Math.floor(j/(5**i))%5)
 return [...v,mod(-v.reduce((a,b)=>a+b,0)),mod(-v.reduce((a,b,i)=>a+b*(i+1),0))]
}
function word(counts){
 const a=counts.map(c=>low.findIndex(l=>c>=l-1&&c<=l+2))
 const lost=a.indexOf(-1)
 if(lost>=0){if(a.lastIndexOf(-1)!==lost)return null;a[lost]=0}
 const p=mod(a[0]+a[1]+a[2]+a[3]+a[4]),q=mod(a[0]+2*a[1]+3*a[2]+4*a[3]+a[5])
 if(p||q){
   const idx=!p?5:!q?4:[0,1,2,3].find(i=>mod(p*(i+1))===q)
   if(idx===undefined||(lost>=0&&lost!==idx))return null
   a[idx]=mod(a[idx]-(p||q))
 }
 const j=a[0]+5*a[1]+25*a[2]+125*a[3]
 assert.deepEqual(encode(j),a)
 return j
}
function shape(index,offset=.23,direction=1,shift=0){
 const s=S[index],start=[]
 for(let t=0;t<25;t++){
  const theta=(t+offset)*60/25*direction+shift
  start.push(max(...supports(s,theta))>1e-12)
 }
 return start
}
function contactCheck(){
 let tests=0,margin=1,erasures=0
 const range=S.map((s,i)=>{
  const vals=new Set()
  for(const dir of [1,-1])for(const offset of [0,.23,.5,.77])for(let w=0;w<6;w++){
   const mask=shape(i,offset,dir,60*w)
   vals.add(mask.filter(Boolean).length)
   for(let t=0;t<25;t++){
    const angle=60*w+(t+offset)*60/25*dir
    for(const p of gate(frame3,s,angle).panels){
      tests++;assert.equal(!!p.count,mask[t])
      for(const arc of p.arcs)if(arc.active){
        assert.equal(arc.cuts.length,2)
        for(const c of arc.cuts)margin=min(margin,c.margin)
      }
    }
   }
  }
  for(let j=0;j<1000;j++)vals.add(shape(i,j/1000).filter(Boolean).length)
  assert.deepEqual([...vals].sort((x,y)=>x-y),[low[i],low[i]+1])
  return [s,...[...vals].sort((x,y)=>x-y)]
 })
 for(let j=0;j<625;j++){
  const a=encode(j).map(x=>low[x])
  for(let w=0;w<6;w++)for(let c=0;c<=25;c++){
    const b=a.slice();b[w]=c
    assert.equal(word(b),j);erasures++
  }
 }
 // Two wrong windows can produce a valid but different output.
 const miss=low[0],hit=low[1]
 const collision=word([hit,hit,miss,miss,miss,miss])
 console.log({tests,margin,range,singleWindowTests:erasures,twoErrorsOnZero:collision})
}
contactCheck()
const masks=Array.from({length:4},(_,b)=>S.map((_,d)=>shape(d,[.23,.57,.08,.98][b],b%2?-1:1)))
// Only this plant knows the gate mask, sender and route. A and B are 042 faces.
function plant(A,B,open){
 const prox=open?F.gate(A.h):0
 const f=-.30*(B.h-target)-.1*(B.h-target)*prox
 free(A,'Z')
 F.step(B,0,f,.8,'Z')
}
function residual(h,v,nowV,z){return nowV-.8*v-.05*z+.30*(h-target)}
function transmit(inner,outer,payload,opt={}){
 const [A,A2]=inner.pair,[B,B2]=outer.pair
 const counts=[]
 for(const [index,d] of encode(payload).entries()){
   let count=0
   const schedule=opt.testMasks||masks[opt.run??0]
   for(const bit of schedule[d]){
    const h=B.h,v=B.v,open=bit&&!opt.block
    plant(A,B,open);free(A2,'Z');free(B2,'Z')
    const e=abs(residual(h,v,B.v,B.z))
    if(e>1e-10)count++
    if(opt.log){
      if(open)opt.log.minOn=min(opt.log.minOn,e)
      else opt.log.maxOff=max(opt.log.maxOff,e)
      opt.log.observed+=+(open!==(e>1e-10))
    }
   }
   // Post-measurement corruption. The stream length never changes.
   if(opt.bad)count+=index%2?-1:1
   if(opt.erase===index)count=0
   counts.push(max(0,min(25,count)))
 }
 assert([A,A2,B,B2].every(s=>s.m===0))
 return counts
}
function audit(){
 const rows=startRows(65392,8),log={observed:0,minOn:10,maxOff:0}
 let clean=0,one=0,blocked=0,serial=0
 for(let n=0;n<4;n++){
  const i=make('fixed',rows[n],.2),o=make('fixed',rows[n+4],.9)
  advance(i,4096);advance(o,4096)
  for(let t=0;t<625;t++){
   const j=(t*247+n)%625
   const c=transmit(i,o,j,{run:n,log})
   clean+=+(word(c)===j)
   const a=c.map((v,k)=>v+((k+n)%2?1:-1))
   a[t%6]=0;one+=+(word(a)===j)
   serial+=+(word(transmit(i,o,j,{run:n,bad:true,erase:t%6}))===j)
   blocked+=+(word(transmit(i,o,j,{run:n,block:true}))===null)
  }
 }
 console.log({clean,one,serial,blocked,log})
 assert.equal(clean,2500);assert.equal(serial,2500);assert.equal(blocked,2500)
}
audit()
// Can the five scales be joined continuously during the closed part of a window?
// This static test does not charge the motor or model inertia. Time is in ticks.
function slewTest(){
 const edge=1.5,enter=1.5*60/25
 const gap=max(...supports(.95,enter))
 assert(gap<0)
 let comparisons=0
 for(const a of S)for(const b of S)for(let j=0;j<=300;j++){
  const u=j/300,t=(2*u-1)*edge
  const s=(1-u)*a+u*b
  const panel=gate(frame3,s,t*60/25).panels
  for(const p of panel){assert.equal(p.count,0);comparisons++}
 }
 console.log({comparisons,closedGap:gap,maxScalePerTick:(.95-.86)/3})
}
// Simulate a constant period error with respect to a fixed receiver sampler.
// Six sender windows have duration 25*(1+error) in receiver ticks. The sender
// then stops transmission. The receiver still consumes exactly 150 samples.
function driftTest(){
 for(const error of [-.05,-.02,-.01,0,.01,.02,.05]){
  let correct=0,erased=0,wrong=0
  for(const dir of [-1,1])for(const off of [.23,.57])for(let j=0;j<625;j++){
   const data=encode(j),counts=[0,0,0,0,0,0]
   for(let i=0;i<150;i++){
    const u=(i+off)/(25*(1+error)),k=Math.floor(u)
    if(k>5)continue
    counts[Math.floor(i/25)]+=+(max(...supports(S[data[k]],dir*60*u))>1e-12)
   }
   const v=word(counts)
   if(v===j)correct++
   else if(v===null)erased++
   else wrong++
  }
  console.log({periodError:error,correct,erased,wrong})
 }
}
slewTest()
driftTest()
// A separate new design, not the NGI 06 fresh bank.
function fresh(){
 const rng=rngFor(770125)
 return startRows(770126,64).map(row=>{
  const phi=2*PI*rng(),gap=(rng()<.5?1:-1)*(15+150*rng())*D
  const axes=[...U,ray(phi),ray(phi+gap)],x=+(rng()<.5),y=2+(rng()<.5)
  const lessons=[x,1-x,y,5-y].map(k=>({k,t:(rng()<.5?-1:1)*(.25+.4*rng())}))
  const queries=axes.flatMap((v,k)=>[1,-1].map(b=>({k,t:b*(.75+.5*rng())})))
  return {row,axes,lessons,queries,bearing:2*PI*rng()}
 })
}
const half=(v,y)=>({p:ang(scale(v,y)),h:H})
function meet(A,B){
 if(!A||!B)return null
 const s=wrap(B.p-A.p)
 const l=max(-A.h,s-B.h),r=min(A.h,s+B.h)
 return r-l>1e-11?{p:wrap(A.p+(l+r)/2),h:(r-l)/2}:null
}
const arc=(axes,y)=>meet(half(axes[0],y[0]),half(axes[1],y[1]))
const primary=p=>arc(U,U.map(u=>sign(dot(u,ray(p)))))
const trim=(A,g)=>A.h>g?{p:A.p,h:A.h-g}:null
function ratio(a,b,B,d,cap,guard){
 const M=meet(trim(B,guard),trim(arc(U,[sign(a),sign(b)]),guard))
 if(!M)return null
 const c=U[1][0],s=-U[1][1]
 let lo=0,hi=Infinity
 if(Number.isFinite(cap)){
   const f=(cap+1/cap)*sqrt((1-c*c)*(1-d*d))+2*c*d
   if(f<2-1e-11)return null
   hi=(f+sqrt(max(0,f*f-4)))/2;lo=1/hi
 }
 for(const side of [-1,1]){
   const [x,y]=ray(M.p+side*(H-M.h))
   const u=a*(x+c*y/s),v=-b*y/s
   if(u>0)lo=max(lo,-v/u)
   else if(u<0)hi=min(hi,-v/u)
   else if(v<=0)return null
 }
 if(hi<=lo+1e-12)return null
 // Keep 1 whenever interior. Limit a midpoint when the far bound is
 // effectively absent. A rounded open endpoint must not cause a huge step.
 if(lo<1&&hi>1)return 1
 return lo>=1?min(2*lo,sqrt(hi*lo)):max(hi/2,sqrt(hi*lo))
}

// This local-only channel bypasses the editable directional map. It measures
// one pair through the same panel powers. No cross-clock carrier product.
function local(clock){
 const {r,i}=observe({pair:clock.pair,T:I},U[0])
 assert(hypot(r,i)>1e-10)
 return atan2(i,r)
}
const point=(c,t)=>F.transform(c.pair[0],'turn',wrap(t-local(c)))
function tick(o,i,n){advance(o,n);advance(i,n)}

function rel(o){
 const p=observe(o,U[0]);assert(hypot(p.r,p.i)>1e-10)
 return wrap(atan2(p.i,p.r)+ang(o.T[0]))
}
function offset(h,k,s){
 const y=(max(-h,s-k)+min(h,s+k))/2
 return .5*(y+s*h/(h+k))
}
function decoded(m,k){
 const A=primary(m),y=wrap(m-A.p)
 let lo=-A.h-k,hi=-lo
 for(let t=0;t<56;t++){
  const s=(lo+hi)/2
  if(offset(A.h,k,s)<y)lo=s
  else hi=s
 }
 return {p:wrap(A.p+(lo+hi)/2),h:k}
}
function enroll(o,i,z,wrong,step){
 const d=observe(o,z).response*(wrong?-1:1)
 assert(d)
 const lesson=half(z,d)
 if(step===0){point(o,lesson.p);return}
 if(step===1){point(o,meet({p:local(o),h:H},lesson).p);return}
 const m=local(o),A=primary(m)
 const B=step===2?lesson:meet(decoded(m,H),lesson)
 assert(B&&meet(A,B))
 const bearing=wrap(A.p+offset(A.h,B.h,wrap(B.p-A.p)))
 point(o,bearing)
 // The opening already carries k. Its handedness now carries one check bit.
 point(i,sign(cos(2*bearing))*2*B.h)
}
function payload(i){
 const w=local(i),j=Math.round(abs(w)*255/PI)
 // Keep full width resolution. End bins do not promise a check bit.
 return j===0?512:j===255?513:2*j+(w<0?1:0)
}
function unpack(counts){
 const a=word(counts)
 if(a===null||a>513||a<=1||a===510||a===511)return null
 return a>=512?{j:a===512?0:255,tag:0}:{j:Math.floor(a/2),tag:a%2?-1:1}
}
function plan(o,message,j,Bmax,G){
 if(!message||!message.j)return null
 const m=rel(o)
 const B=decoded(m,(message.j-.5)*H/255)
 const [a,b]=U.map((u,k)=>observe(o,u).gain*(k===j?-1:1))
 const [x,y]=U.map(u=>unit(apply(o.T,u)))
 const d=-dot(x,y),s=sqrt(1-d*d)
 const r=ratio(a,b,B,d,Bmax,G)
 if(r===null)return null
 // Keep the outer local angle intact. Turn the map's output frame instead.
 const tx=scale(ray(m+atan2((b-a*d)/s,a)),sqrt(r))
 const ty=scale(rotate(tx,-Math.acos(d)),1/r)
 const T=[tx,scale(add(ty,scale(tx,-U[1][0])),1/U[1][1])]
 if(Number.isFinite(Bmax))assert(aspect(T)<Bmax+1e-7)
 return T
}
function estimate(mNow,T,tag){
 const [x,y]=U.map(v=>unit(apply(T,v)))
 const p=ang(x)
 if(!tag||abs(dot(x,y)-.5)>1e-8||abs(cos(p))<1e-8)return null
 const p0=wrap(p+(sign(cos(p))===tag?0:PI))
 const delta=.5*wrap(2*mNow-p0)
 // Allow the 80-degree fault range. At larger residuals abstain.
 return abs(delta)<=80*D+1e-9?delta:null
}
function send(i,o,n){
 const j=payload(i)
 return unpack(transmit(i,o,j,{run:n%4,bad:true,erase:n%6}))
}
function grade(o,axes,labels,queries,guard=false){
 for(const [k,v] of axes.entries()){
   for(const t of guard?[0,5*D,-5*D]:[0])
    if(observe(o,rotate(v,t)).response!==labels[k])return false
 }
 return queries.every(({k,t})=>observe(o,scale(axes[k],t)).response===labels[k]*sign(t))
}
function run(bank,seed){
 const rng=rngFor(seed),starts=startRows(672015,1024)
 const R={seed,n:0,learned:0,ok:0,refused:0,harmed:0,checked:0,oldRepair:0,newRepair:0,
  veto90:0,alias180:0,wrongTag:0,undo:0,undoBlocked:0,evenVeto:0,maxError:0,maxErrorUndo:0}
 for(const line of bank)for(let mask=0;mask<16;mask++){
  const {axes,row,bearing,lessons,queries}=line
  const y=axes.map((_,k)=>mask>>k&1?-1:1)
  if(!meet(arc(U,y),arc(axes.slice(2),y.slice(2))))continue
  for(let j=0;j<2;j++){
   const n=R.n++,o=make('fixed',row,bearing),i=make('fixed',starts[n],rng()*2*PI)
   for(const [step,{k,t}] of lessons.entries()){
    const z=scale(axes[k],t)
    enroll(o,i,z,observe(o,z).response!==y[k]*sign(t),step)
    tick(o,i,1)
    if(step%2===1)tick(o,i,4096)
   }
   R.learned+=+grade(o,axes,y,queries)
   const before=axes.map(v=>observe(o,v).gain)
   const m=rel(o)
   // The planner sees only the decoded width, current outer state and selectors.
   const first=send(i,o,n),T=plan(o,first,j,9,5*D)
   if(T)o.T=T
   tick(o,i,4096)
   if(!T){
    R.refused++
    if(!grade(o,axes,y,queries)||axes.some((v,k)=>abs(before[k]-observe(o,v).gain)>=1e-9))R.harmed++
    continue
   }
   const labels=y.map((v,k)=>k===j?-v:v)
   const e=max(...U.map((u,k)=>abs(observe(o,u).gain-(k===j?-1:1)*before[k])))
   R.maxError=max(e,R.maxError)
   if(e<1e-9&&grade(o,axes,labels,queries,true))R.ok++
   // These three counterfactual tests read angles only, with no state writes.
   if(first.tag&&abs(cos(ang(T[0])))>=1e-8)R.checked++
   R.veto90+=+(estimate(rel(o)+H,T,first.tag)===null)
   const d180=estimate(rel(o)+PI,T,first.tag)
   R.alias180+=+(d180!==null&&abs(d180)<1e-9)
   const fault=((n%2)?1:-1)*(50+29*rng())*D
   F.transform(o.pair[0],'turn',fault)
   const second=send(i,o,n+3)
   const mNow=rel(o),p=ang(o.T[0])
   const classic=wrap(4*mNow-2*p)/4
   R.oldRepair+=+(abs(wrap(mNow-classic-m))<1e-9)
   const wrong=estimate(mNow,o.T,-second.tag)
   R.wrongTag+=+(wrong!==null&&abs(wrap(mNow-wrong-m))>1e-8)
   const delta=estimate(mNow,o.T,second.tag)
   if(delta===null){R.undoBlocked++;continue}
   F.transform(o.pair[0],'turn',-delta)
   R.newRepair+=+(abs(wrap(rel(o)-m))<1e-9)
   const rev=plan(o,second,j,Infinity,0)
   if(!rev){R.undoBlocked++;continue}
   o.T=rev
   tick(o,i,4096)
   const e2=max(...U.map((u,k)=>abs(observe(o,u).gain-before[k])))
   R.maxErrorUndo=max(R.maxErrorUndo,e2)
   if(e2<1e-9&&grade(o,axes,y,queries))R.undo++
   R.evenVeto+=+(estimate(rel(o),o.T,second.tag)===null)
  }
 }
 console.log(R)
}
run(original,80417)
run(fresh(),80418)
// END PILOT08
```
