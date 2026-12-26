# NGI 06 · Can two mirrored triads each remember one edge?

**Yes, when the inner and outer clocks can compare phase.** The inner faces retained the two boundaries of the allowed interval. Their angular separation supplied its width. Comparing just one face to a live outer reference located the interval. The controller retired the training flag and kept no separate width, input list, teacher bits or snapshots.

[Explore the first repair in your browser](Inspect_edges.html) · [42 policies on two banks](results/summary.csv) · [Independent blind run](results/blind.json) · [Work order](NGI_06.md)

I would keep the inner clock as a **constraint memory** in this experiment. At a maximum aspect of 9, it supported 148 more successful edits on the original layouts and 132 more on fresh layouts than the ordinary two-line calculation, with no new loss of either later sign. Storing two ordinary floating-point numbers matched the live edges at lower simulation cost. The evidence favors remembering the constraints. It gives no efficiency advantage to oscillators.

## The first avoidable mistake

On group 0, mask 7, the instruction was to reverse X. The ordinary edit gave the right answers on X and Y. It quietly reversed Y′. With the same two primary gains and the same stretch factor $q=3$, varying the length ratio $r=\|TX\|/\|TY\|$ corrected the mistake.

| Measured gain | Before | Ordinary edit | Inner edges, aspect at most 9 |
|---|---:|---:|---:|
| X | −0.50000 | +0.50000 | +0.50000 |
| Y | −0.50000 | −0.50000 | −0.50000 |
| X′ | −0.96004 | −0.09672 | −0.38990 |
| Y′ | +0.72239 | **−0.30397** | **+0.08222** |

The two stored edges were 73.75° and 193.75°. The primary signs allowed −30° to 90°. The overlap was narrow. The chosen normal landed at 78.15°, with $r=0.21607248$ and aspect 6.98231. The uncapped midpoint policy used $r=0.14406055$, with aspect 10.01426. Imposing the cap **before** choosing a ratio let 36 more original edits through than rejecting the supplied rule's choices afterward.

The first impossible request was already group 0, mask 1, editing X. Its signed rays had angular slack −8.126°. No homogeneous planar sign boundary could serve them all. The live controller declined and kept its responses. The first feasible request declined at cap 9 was group 7, mask 4, editing Y.

[Ordinary failure](results/original/basic.json) · [Bounded repair](results/original/cap9.json) · [Unrestricted repair and impossible trace](results/original/edges.json)

## What survived after the cues disappeared

Each bank had 64 layouts, eight feasible four-sign histories per layout and two requested reversals per history. The 1,024 requests include 512 possible and 512 impossible sign patterns in each bank. Rows repeat layouts and histories. The counts describe these designs. They do not estimate independent population probabilities.

A success required correct learning first, actual acceptance, both requested primary gains within $10^{-9}$, all four target signs after 4,096 further free updates and correct decisions on both signs of each cue at new magnitudes. A refusal never earns a success. In the table the last column counts accepted edits that broke a previously correct later sign. Pairs are **original / fresh**.

| Policy | Successes | Refused out of 1,024 | Later signs harmed |
|---|---:|---:|---:|
| One clock, direct two-line solution | 336 / 330 | 0 / 0 | 688 / 694 |
| Reuse the whole 05 interval as a veto | 0 / 0 | 1,024 / 1,024 | 0 / 0 |
| Inner pair can only veto the ordinary answer | 336 / 330 | 688 / 694 | 0 / 0 |
| Wrong inner interval from a different layout | 162 / 151 | 477 / 482 | 385 / 391 |
| Two live edges | **512 / 512** | 512 / 512 | 0 / 0 |
| One cross-clock comparison plus local opening | 512 / 512 | 512 / 512 | 0 / 0 |
| Inner midpoint plus explicit scalar half-width | 512 / 512 | 512 / 512 | 0 / 0 |
| One clock plus two numeric endpoints | 512 / 512 | 512 / 512 | 0 / 0 |
| Privileged access to withdrawn directions | 512 / 512 | 512 / 512 | 0 / 0 |

With the return blocked, declining everything preserved the old answers. Falling back to the direct rule reproduced its losses. Of the ordinary rule's losses, 176 / 182 were avoidable even counting only feasible requests. The earlier 05 interval still includes the very lesson being revoked. Treating it as binding rules out any reversal. A separate [pair of indistinguishable histories](phase/README.md) demonstrates why dropping an old constraint can require information that the merged interval lost.

In the [isolated repeat](sealed.mjs), the evaluator assigned each answer and returned one error bit per presentation. After training, it sent only X or Y as an index. The worker inferred the block change. It accepted no scoring probes until the write or refusal and a further 4,096 updates were over. It then allowed only the final read and reset. **All 2,048 decisions and ratios matched exactly.** Maximum primary gain errors were $3.34\times10^{-15}$ and $4.62\times10^{-14}$ or less. No physical message travels through a portal in this test.

## What the geometry contributes

Let $S_{IA},S_{IB}$ be the two inner collective sums and $S_{OB}$ the second outer sum. For a registered comparison of two faces, read the phase from the original three panel powers,

$$
\phi(A,B)=\operatorname{atan2}\!\left(\sqrt3(P_1-P_2),\,2P_0-P_1-P_2\right)=\arg(A\overline B).
$$

Both of these reconstructions worked.

$$
L=\phi(S_{IA},S_{OB}),\qquad
H=\phi(S_{IB},S_{OB}),\qquad
(H-L)\bmod 2\pi=\phi(S_{IB},S_{IA})\bmod 2\pi.
$$

Use the ordered counterclockwise arc from $L$ to $H$. Its half-width can be computed and discarded. On the first lesson the endpoints are antipodal. Choosing the shorter signed arc reversed 6 of 16 test semicircles through rounding. The ordered reading handled all 16. A common turn of all four faces cancels. A common turn of the inner faces alone keeps their local reading fixed while shifting both endpoints relative to the outer clock.

**Access added for NGI 06.** Mirrored initialization alone provides no teaching rule. This experiment independently turns both inner faces and compares phase across clocks using the existing three-power formula. One cross-clock pairing plus the usual local pairing is sufficient. A missing coherent reference leaves the position ambiguous in this encoding. [Phase tests, drift and the counterexample](phase/README.md) give the limits. The native dynamics, shell geometry, contact law and the accepted research package were untouched.

## How the controller learns and edits

1. Present each vector $z$ once, with a single correctness bit. Multiply the observed sign by −1 for an error or +1 otherwise. The signed vector gives a semicircle of admissible normals. An abstention or empty intersection is a training failure.
2. During X and Y lessons the inner edges hold the running primary interval. At the block change the primary constraints can be reconstructed from **current** responses to the two fixed axes while $T=I$. The controller reuses the inner faces exclusively for X′ and Y′. Each accepted lesson points the outer pair at the midpoint of the joint interval. No original sample needs to be replayed.
3. At edit time read the two primary gains and reverse the selected one to obtain $(a,b)$. Write $U=[X\ Y]$. The candidate normal in the original input plane is proportional to $n(r)=U^{-T}(ra,b)^T$. Keeping it between the two edge vectors gives two linear inequalities in $r$. The learner can intersect these without reconstructing either original protected input.
4. Let $c=X\cdot Y=-1/2$ and let $d$ be the cosine between their images. For the first reversal the familiar branch gives $d=-c=1/2$. The other root is $2ab-d$. Skip singular images. Before choosing $r$, a cap $B$ on the singular-value ratio adds
$$
r+1/r\le (B+1/B)\sqrt{(1-c^2)(1-d^2)}+2cd.
$$
Keep $r=1$ when possible. Otherwise use the geometric midpoint of positive finite bounds, half a lone upper bound or twice a lone lower bound. The map first rescales the X,Y basis by $\sqrt r,1/\sqrt r$, then stretches the bisector by $\sqrt q$ and the perpendicular by $1/\sqrt q$, where $q=\sqrt{3(1+d)/(1-d)}$. A uniform resize cancels from normalized gains.
5. Predict the two gains and compare the candidate normal with the live edges. Recompute after one free tick, then write only the outer map and outer first face if the tests pass. The inner faces keep their constraints throughout. The candidate is evaluated analytically. The controller never parks a copy of the outer state or borrows the inner memory for rehearsal. The ordinary rule gets the same one-tick delay.

[Receiver](memory.mjs) · [Evaluator](study.mjs) · [Independent two-line reproduction](replay/README.md)

### Distortion and sign margins

| Conditions | Original successes | Fresh successes |
|---|---:|---:|
| Cap 3, standard angle | 336 | 330 |
| Cap 3, either angle | 342 | 344 |
| Cap 9, either angle or standard | 484 | 462 |
| All four input signs guarded through ±5°, no cap | 456 | 442 |
| Same guard and cap 3, standard / either | 250 / 302 | 248 / 284 |
| Same guard and cap 9, either angle or standard | **438** | **422** |

Each row started with 512 sign-feasible requests per bank. All other requests were declined without damage. The guard shrinks the allowed normal interval on each side and also guards both new primary signs. Gain precision is evaluated at nominal inputs. The unguarded, uncapped standard policy reached aspects 4,171.71 and 1,154.13. Its empirical 95th percentiles were 21.76 and 49.86. A tiny interval near an edge can be an expensive way to save a sign.

[Independent bounds](bounds/README.md) agreed on every original-bank decision in ten first-edit comparisons. Integer interval checks additionally excluded **all four analog targets together** for each original request, even with $10^{-5}$ absolute tolerance, both angle branches and no cap. This result is specific to one nonsingular planar linear map, the normalized reader and the recorded bank. Preserving all four or reversing all four passed the necessary-condition controls.

### Second revision using the same two edges

No retraining, edge refresh or restore occurred. The second request followed the first 4,096-tick hold. It used the then-current primary gains and the same protected interval. Another 4,096 free updates preceded grading.

| Request after a successful first edit | Original | Fresh |
|---|---:|---:|
| Reverse the same primary again, uncapped | 512 / 512 | 512 / 512 |
| Reverse the same primary again, cap 9 | 484 / 484 | 462 / 462 |
| Reverse the other primary, uncapped | 100 / 512 | 120 / 512 |
| Other primary, cap 9, standard | 0 / 484 | 44 / 462 |
| Other primary, cap 9, either angle | 22 / 484 | 44 / 462 |

For the other-primary requests, only 100 and 120 final sign patterns were geometrically possible among those trials. All succeeded without a cap. Every declined second request retained its first answers and gains within tolerance. No second edit lost a later sign. Undoing an answer does not imply restoring all oscillator coordinates or later gains.

The [independent second-edit calculation](second.json) found a lowest distortion infimum of 9.35790 for the original standard branch. Allowing both image angles reduced it to 8.65334. These are floating-point checks against the original rays, distinct from the first-edit integer bounds.

## Noise and counterexamples

The following tests used cap 9 and the standard branch. Each bank again started with 1,024 requests. A failed lesson prevented an edit. Strict success also required a correct pre-edit state.

| Perturbation | Edits accepted, original / fresh | Strict successes | Previously correct histories losing a later sign during edit |
|---|---:|---:|---:|
| None | 484 / 462 | 484 / 462 | 0 / 0 |
| Lessons rotated independently up to 1°, supplied block | 480 / 458 | 478 / 455 | 2 / 2 |
| Same, with 1.1° input guard | 471 / 452 | 471 / 451 | 0 / 0 |
| Same noisy lessons, infer block within 1.1° | 477 / 453 | 470 / 438 | 7 / 11 |
| Independent 2% correction-bit flips | 463 / 438 | 440 / 419 | 0 / 0 |
| Final actuator turn error up to 1° | 484 / 462 | 0 / 0 | 5 / 2 |
| Same turn errors, veto unsafe angular endpoints | 462 / 438 | 0 / 0 | 0 / 0 |

- **Block transition.** A supplied flag announces the primary or protected block. Clean inference by distance to either known unoriented line, tolerance $10^{-8}$ radians, agreed on every request. Exact inference rejected all noisy histories. At 1.1° tolerance, 41 / 87 histories had a boundary error. An unannounced later direction very close to a primary can be mistaken for it.
- **Bad teaching.** Corrupted bits affected 88 / 87 episodes. Of 463 / 438 accepted, 23 / 19 were already wrong before writing. In 11 / 7 accepted cases a later sign was wrong at the end. Preserving a mistaken lesson is a failure against the true task.
- **Probe noise.** Among accepted cap-9 edits, independent ±5° queries produced 78 / 87 individual errors across 3,872 / 3,696 probes. Adding the all-four 5° guard gave zero across 3,504 / 3,376 probes, with fewer acceptances. Each accepted edit also passed both angular endpoints. A turn error after stretching is a different disturbance. Testing the two extreme turn directions preserved all nominal signs on 462 / 438 accepted writes, with **zero** strict gain successes. This veto tests angular signs and assumes a resolved carrier.
- **Timing and abstention.** The [replay study](replay/README.md) reproduced all 12 supplied rows. Direct calculation and inner rehearsal each gave 8,192 clean two-line gain successes. All 128 raw-response misses occurred on the first wait. Extra settling eliminated them. The protected cue's two side powers exchanged places. Near the raw abstention limit the gains passed while a sign went unreadable. [First failures](replay/first.json) include nearly parallel and singular cases.

**Recommendation.** Keep both inner edges, compare one to the live outer reference and use cap 9 with the 5° input guard when preserving decisions matters most. Keep the two-number control alongside it. Before enlarging the system I would test how to detect a slipped reference or an incorrect teaching bit without using old examples. Those failure modes can look like a perfectly coherent memory.

## Reproduction and resource accounting

The original cases use NGI 05 continuous design.json. The fresh generator uses seed 7,411,406 for randomized orientations, lesson order within each pair, signs of presentation, magnitudes and a signed protected gap with absolute value between 15° and 165°. Separate streams generate face preparations and perturbations. X and Y stay fixed at 0° and −120°. No later gap is passed to the controller. The selector is supplied and the sequence has two blocks.

| Persistent state | Numeric slots in this implementation |
|---|---:|
| One 042 pair, including its two clamped accumulators | 22 |
| Two 042 pairs, including four clamped accumulators | 44 |
| Outer directional map, stored as four matrix entries | 4 |
| Added width with live endpoints | 0 |
| Added width with inner midpoint control | 1 |
| One-clock explicit endpoint control | 2 beyond the outer pair and map |

Each face has six real channel components, a counter, z, m, h and v. All m values stay zero. After enrollment the live endpoint policy has **48 numeric slots** including the map. The explicit control has **28**. The direct baseline has 26 and uses an extra width during 05 enrollment. The endpoints are two continuous quantities, at binary64 precision here. Model kind and policy settings are fixed configuration. During training one three-state flag distinguishes empty, primary and later blocks. It is deleted on completion. The harness counts lessons and aborts on a detected rejection. The current presentation, its correctness bit, two measured gains, reference readings, trial direction, bounds, candidate matrix and requested index are temporary. Neither the grader's logs nor the negative control's mismatched signal tape are learned state.

All clocks take 128 settling ticks, one per lesson, 4,096 after each of the two blocks, one for planning and 4,096 after the decision. This is 12,421 ticks per active pair for a completed first trial, plus 4,097 for an attempted second edit. The extra pair doubles the free face updates. Analytical comparisons and turns are instantaneous in this model. No wall-clock speed advantage is claimed.

[Summary CSV](results/summary.csv) counts training failures separately from edit refusals. In the detailed rows, `newDamage` tracks any later sign change from the pre-edit reading, including a repair. `noPriorErrorDamage` in the summary restricts this to previously correct histories. Query columns ending in `Accepted` count point errors on accepted edits, four probes per pair per noise level. The individual JSON files preserve first examples, including lessons, proposals, powers and grades. [Matched controls](results/comparisons.csv) include numeric endpoints under matched caps, input guards and noise.

### Run locally

Use Node 24.24.0 with the original sibling folders `../NGI_05_20261225/continuous` and `../..`. Use Command Prompt in this folder. The scripts use Node built-ins and the existing local geometry and receiver modules.

```cmd
conda activate torment
node run.mjs
node blind.mjs
node check.mjs
node second.mjs
node view.mjs
```

The default pool uses ten workers. `set NGI_WORKERS=4` reduces it. After the main results exist, `node repeat.mjs` reruns the first three commands in temporary output storage and compares all 175 files byte for byte. The clean repeat matched on this installation. The [second-edit results](second.json) and [interactive viewer](Inspect_edges.html) are separate local outputs. The substudies have their own instructions for [replay](replay/README.md), [phase](phase/README.md) and [bounds](bounds/README.md).

Standalone numerical study, 25 December 2026. No app integration, kernel edit, Lean certificate or production memory claim.
