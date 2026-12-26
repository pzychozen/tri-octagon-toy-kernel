# NGI 07 · Sending memory by the duration of contact

**The outer clock recovered the inner interval width by counting changes in its own velocity.** The controller edited the learned responses without a cross-clock phase product or a replay of the later cues. This worked on the four live simulated triads. We added a scale control and a receiver that measures the spring response. The original fixed-speed, fixed-scale gate carried no width information.

[Try the timing experiment](Gate_duration.html) · [All results](summary.csv) · [Mixed edits](sequences.csv) · [Slip repairs](repairs.csv) · [Original handoff](NGI_07.md)

## The answer to Hilmir's two questions

**Can the clocks catch their own mistakes?** Sometimes. After one standard edit the directional map contains a check on the original outer bearing. With a trustworthy map, the receiver could undo small differential slips before changing its answer again. An inner slip can instead produce a valid but inaccurate width. In the original bank, half of the single incorrect teaching bits caused an impossible intersection. The other half looked exactly like correct teaching of something else. An additional trusted check would be needed to tell those apart.

**Can the gate carry the width?** Yes, with an explicit encoding rule. At the 120° example in the viewer the sender chooses symbol 170 of 0–255. At unit spacing it sets the inner scale to about 0.929908 for one 60° sweep. The gate opens for 171 of 258 ticks. The outer clock counts 171 spring responses and reconstructs 120°. Block the spring and the reading disappears. Add one false tick and symbol 171 arrives. Set spacing to three and the same error is corrected.

**My preferred experiment** uses halfway placement, an 8-bit width, a conservative allowance for rounding, aspect at most 9 and a 5° input margin. Use unit spacing with a calibrated count, spacing two to reject a one-tick error, or spacing three to correct it. These variants use the same four triads. They have different elapsed costs.

## The new placement and its cost

Write the known primary arc as $A=(p-h,p+h)$ and the protected arc as $B=(p+s-k,p+s+k)$ on a common unwrapped angular interval. The handoff places the outer local angle at $m=p+hs/(h+k)$ and the inner local separation at $w=2k$. Both fractional distances from the two centers are $|s|/(h+k)<1$. Within a primary sector,

$$
k=|\operatorname{wrap}(w)|/2,\qquad
s=\operatorname{wrap}(m-p)(h+k)/h.
$$

The primary sector is reconstructed from the underlying outer direction and known X and Y. A common turn of either pair cancels. The outer angle now carries information about the position of B, so an edit rotates the output of the directional map instead of moving that angle. The inner pair carries the opening. This changes the premises of the NGI 06 counterexample, which used the midpoint of the overlap.

Two observations reduce the required interfaces.

- The first protected lesson always gives a semicircle. At the fourth lesson the known schedule supplies its half-width of 90°. Both local settings can be written by the enrollment controller. This is supervised training with shared access to the current lesson, the error bit and both actuators.
- After a write, the controller can recover $m$ from the current mapped complex response on X by adding $\arg(TX)$ to its phase. The spring runs use that route. An independent [calculation from the two primary gains](blend/README.md) also works when the two normalized image directions are independent. Either route depends on knowing the current map and on adequate precision.

The [interpolation study](blend/README.md) selected a 50% blend of the old midpoint and the new position on the original layouts before testing fresh layouts. The inverse is piecewise linear and its worst slope is at most 8 in one primary sector. Full proportional placement bounds it by 4. The blend changed the initial gains less. Its mean absolute change relative to the midpoint was 0.01523 on original layouts and 0.01992 on fresh layouts, versus 0.03029 and 0.03943 for the full displacement. Initial sign margins could still be as narrow as 0.00793°.

## First edit after withdrawal

Each bank contains 64 layouts, eight feasible four-sign histories per layout and two possible edit indices. For each bank 512 of the 1,024 requested sign patterns are geometrically feasible. A successful clean write preserves one primary gain, reverses the other to absolute error below $10^{-9}$ and retains both later signs after 4,096 free updates. A guarded write must also pass probes at both ends of the ±5° range around all four original inputs. These are layout counts with repeated histories.

| Policy | Original successes | NGI 06 fresh successes |
|---|---:|---:|
| NGI 06 edges with correct registration | 512 | 512 |
| NGI 06 with unknown inner common rotation | 161 | 166 |
| NGI 06 enrollment, then midpoint inversion from local readings only | 412 | 392 |
| Local midpoint even during enrollment | 256 | 256 |
| Full proportional placement, direct local readings | 512 | 512 |
| Same with cap 9 | 470 | 458 |
| Same with cap 9 and 5° guard | 434 | 408 |
| Halfway placement, cap 9 and 5° guard | 438 | 416 |
| Full placement, 8-bit live spring, cap 9 and 5° guard | 434 | 408 |
| Halfway placement, 8-bit live spring, cap 9 and 5° guard | **438** | **414** |
| Full placement, 8-bit live spring, uncapped | 510 | 512 |
| Full placement, 12-bit live spring, uncapped | 512 | 512 |

The four live-spring rows had zero wrong writes. All other requests in these rows were refused with the old gains and signs intact. The 12-bit uncapped run also undid every accepted edit. It cost 4,098 updates per transmission and the worst original aspect reached 71,874. Recovering every feasible sign pattern is expensive near the boundary. Unrestricted direct placement peaked at 5,445.52 on the same bank.

The supplied pilot's separate new bank uses seeds 770125 and 770126. Its guarded count was 414 **with full proportional placement**. That 414 and the half-blend spring result on our own fresh layouts refer to different experiments. The [independent replay](replay/README.md) also reproduced the original 13 numerical failures of the unbounded midpoint ratio selector. The revised choice limits the step from the nearer ratio boundary, preventing an almost open interval from producing an enormous artificial midpoint.

## How a clock hears the opening

The added actuator converts the inner local separation to a temporary scale using the inverse of the existing 043–044 arc support law. The detector on one outer face uses its preceding height and velocity and its current velocity and $z$,

$$
E_t=v_{t+1}-0.8v_t-0.05z_{t+1}+0.30(h_t-h_*).
$$

The 042 spring contributes $-0.1(h_t-h_*)p_A$ on open ticks and zero otherwise. Count $|E_t|>10^{-10}$. The decoder sees the resulting count and a fixed timing convention. It has no access to the donor, its scale, its phase, or the true gate mask. The force is invisible at the equilibrium height or below the detector threshold. Changes in other unmodeled forces can masquerade as messages.

In clamped spring-only mode the force changes height and velocity. Neither feeds the oscillator update. In the [separate channel audit](gate/README.md), receiver oscillator coordinates matched equal-duration free runs exactly, and the in-place spring update matched the historical 042 write on 512 prepared cases. All 198,144 finite-panel comparisons matched the analytic mask. Blocked and gain-only controls both produced 1,024 unreadable frames per bank in the learning experiment. The full gain-plus-spring route matched spring-only decisions in these tests.

At fixed scale 0.84 every message produced 15 open ticks at the tested speed. A new actuator is therefore essential for this particular encoding. Eased rotation without recalibration failed all 256 symbols. Rounding scale to 0.01 recovered 14/256. The tested 0.0001 scale grid recovered all 256. A separate two-sweep test measured the open fraction locally and recovered 512/512 prepared widths with unknown start, both directions and up to 10% constant period mismatch. That test used 2,833 updates and a resolved, noiseless force.

### Repeated edits and faulty counts

Each stream had eight requests, with a new independent common rotation of each pair before each decision and 4,096 free updates afterward. Each bank supplied 1,024 streams. No controller had an undo log. Each accepted change was relative to its current primary gains. The bounds below are checks against the same deterministic schedule.

| Method | Writes out of 8,192 original | Writes out of 8,192 fresh |
|---|---:|---:|
| Two numerical endpoints, guarded | 3,047 | 2,939 |
| Halfway placement, direct width, guarded | 3,047 | 2,929 |
| Halfway placement, live spring, guarded | 3,047 | 2,912 |
| Same with ±1 count error on every frame, spacing three | 3,047 | 2,912 |
| Full proportional, direct local, uncapped and unguarded | 4,060 | 4,085 |

Every live write in the two guarded spring rows passed the margin check. All 10,425 refusals per combined run preserved the current answers. No protected sign was lost. The worst summed primary error bound across eight clean or one-tick-corrected spring decisions was below $6.61\times10^{-15}$. These are repeated decisions on four learned directions. They do not establish general learning capacity.

At 8 bits a frame uses $(256+1)a+1$ updates for spacing $a$. At spacing one, a count error can look valid. At two, both directions of one-tick error are rejected at 515 ticks. At three, nearest-multiple decoding corrects one tick at 772 ticks. An error of two ticks broke the 5° margin in three original accepted trials. A cleanly transmitted wrong width is a different fault.

### What can be detected without old cues?

1. **Post-edit outer slip.** For the standard branch, an odd number of reversals leaves the image cosine at $+1/2$. The bearing of $TX$ then equals $2m$ modulo π. A new bearing $m'$ gives the estimate
$$
\widehat{\delta}=\frac14\operatorname{wrap}(4m'-2\arg(TX)).
$$
   This works for a post-write disturbance strictly below 45° with an intact map. It uses no stored initial angle. After an even number of reversals this check vanishes. The [replay derivation](replay/README.md) tests the estimate alone. Our [live repair test](repairs.csv) also turned the first outer face back by the estimated slip before requesting undo. The first edit was guarded. The undo followed the handoff and was uncapped and unguarded.
2. **Inner slip.** Many widths give the same chosen map. Recomputing the expected ratio caught 162 of 512 original +1° differential inner slips after an uncapped edit. Even a perfect duration decoder cannot infer what the sender meant before a slip. The [indistinguishable histories](replay/detect.json) give explicit examples.
3. **Wrong feedback.** One flipped correctness bit in each of four positions across 512 original histories gave 2,048 trials. Exactly 1,024 caused an empty intersection during learning. The remaining 1,024 had the same received lessons, feedback and final state as a different valid history. No zero-false-alarm rule can distinguish those alternatives from these data. Logical consistency cannot identify the teacher's intention.
4. **Wrong schedule.** Swapping presentations two and three cut unrestricted successes to 150 / 154. Checking known primary lines before accepting the transition caught all tested swaps. Coincident rays defeated that check. A 0.002° slip near one primary-sector boundary shifted the decoded center by nearly 120°. [Boundary tests](replay/BOUNDARY.md) include the exact construction.

| Fault before undo | Alarms out of 852 | Original gain pair restored |
|---|---:|---:|
| Clean | 0 | 852 |
| +1°, alarm only | 852 | 0 |
| +1°, repair | 852 | 852 |
| Uniform draw within ±35°, repair and ±1 count error | 852 | 852 |
| +90°, attempted repair | 0 | 0 |

Restoration requires the original primary gains and all four signs after the second hold. The check cannot diagnose an untrusted map, a wrong initial lesson or an arbitrary turn. A false assumption about the slip range can actively cause a wrong correction.

**A separate check bit inside the geometry.** The local separation has two possible senses for the same width away from 0 and π. We chose its sense from the parity of a 4,096-bin outer angle and a 128-level half-width index. The duration then carries seven width bits and this one check bit. This is an added enrollment rule. It costs width precision. It requires no extra persistent scalar. It caught all 2,048 trials of each tested single-bin outer, single-bin inner and single-count fault. Two inner bins passed the check silently. Independent uniform ±1° disturbances on both local readings triggered 529 / 503 alarms per 1,024 requests. A detected error after a physical slip can prevent a write while leaving the already slipped state wrong. This check only detects some changes since enrollment.

## Precision, cost and reproducibility

A bounded decoder uses the smallest possible half-width and the two extreme outer bearings in the same primary sector. It intersects the resulting allowable arcs and refuses if the bearing uncertainty crosses a sector boundary. [Derivation and calibration](blend/README.md) include nearly flat interpolations. With four width bits, nearest-value decoding lost the margin on 18 of 414 fresh accepted writes. Accounting for uncertainty gave 394 clean guarded writes and no lost margins. With 12 bits on both local angles and all mapped phases rounded too, none of 434 / 408 accepted commands met the strict gain tolerance. Keeping precise mapped feedback for the actual rotation and bounding decoder uncertainty gave 434 / 406 strict guarded successes. An eight-bit message does not make the whole device eight-bit.

**Resources.** Four live 042 faces use 44 numeric fields including the four clamped accumulators. The directional map uses four more numbers. Map rotation now has a functional role in retaining the raw outer bearing. The primary layout, known teaching schedule, controller constants, time convention, raw local observations during teaching and actuators are real assumptions. The two-endpoint control uses 28 numeric fields including its map. Message scales, counters, two previous local motion values and trial calculations are temporary. Each stream uses 128 settling ticks, four presentation ticks, 4,096 free ticks after each pair of lessons and 4,096 after each decision. Direct planning takes one tick. The corresponding whole transmission replaces that tick in timing runs. No scale-slew time, hardware work, sensor calibration cost or processing latency is modeled.

**Information boundary.** The [grader](grade.mjs) and [participant](sealed.mjs) run in separate Node processes. During supervised enrollment the grader delivers one vector and one correctness bit at a time. After withdrawal the experiment driver applies disturbances, then the [learner](clock.mjs) receives a selector and observes the serving clock and the chosen link. The old protected vectors, labels and grader records stay outside planning. The deliberately wrong-width control substitutes another history. The compensated 06 control knows the applied common turn. The grader reads current responses and map coefficients for scoring only. Signed final probes enter the participant after editing has been disabled. [Policy settings](policies.mjs) distinguish direct, simulated count and live spring conditions.

**Data guide.** In [summary.csv](summary.csv) columns without the `all_` prefix describe the first decision. The strict count uses the primary gains immediately before each decision, so it measures local correctness following any disturbance. Use validBefore, newLoss, laterLost and the separate original-gain undo check to diagnose prior damage. A refusal is scored separately. [Sequences](sequences.csv) include all requests. Per-condition CSV and first examples appear under [original](evidence/original) and [fresh](evidence/fresh). Session states are never restored for another decision.

Use Node 24.24.0 from Command Prompt here with the NGI 05, NGI 06 and toy checkout siblings in place.

```cmd
conda activate torment
node grade.mjs
node check.mjs
node view.mjs
node repeat.mjs
```

The last command reruns the 60 conditions on both banks into temporary output storage. All 240 sealed result files matched byte for byte. [Pilot](replay/README.md), [boundary](replay/BOUNDARY.md), [timing](gate/README.md) and [interpolation](blend/README.md) include separate reproduction instructions. The interactive page recalculates a spring-only sweep from a settled example. All 256 symbols at all three spacings were checked in Firefox with the spring enabled and blocked.

Standalone numerical research, 25 December 2026. The new controller, timing logic and error tests live here only. No edits were made to the native kernel, Lab, accepted reference or public repository. No hardware or Lean claim is made.
