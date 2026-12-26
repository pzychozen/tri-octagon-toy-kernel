# The experiment and the limits of one angle

[Main results](README.md) · [Receiver](receiver.mjs) · [Evaluator](experiment.mjs) · [Independent audit](check.mjs)

## Existing hardware model and the proposed rule

For the two live 042 states let \(A\) and \(B\) denote their balanced complex sums, each divided by \(\sqrt 3\). The Lab provides the three panel weights \(w_k\) with the measured order \(1,e^{2\pi i/3},e^{-2\pi i/3}\). As in Handoff 04 the proposed query multiplies each existing panel weight by the incoming signal \(z\). The three resulting power measurements satisfy

\[
 P_k=\tfrac13|A+w_kzB|^2,\qquad
 R=P_0-\tfrac12(P_1+P_2)+i\tfrac{\sqrt3}2(P_1-P_2)
    =A\overline B\,\overline z .
\]

Write \(C=A\overline B\). Only the powers enter the learner. Its reply is \(y=\operatorname{sign}(\Re R)\) with abstention below \(10^{-10}\) in absolute value. No lesson or scored read abstained. The diagnostic signed gain is \(\Re R/|R|\) on positive inputs. Multiplying the first face by \(e^{i\theta}\) shifts \(\arg C\) by \(\theta\). The signal and the proposed software operation are distinct from the free 042 update.

For a signed lesson \(z=t u\) let \(f\) be 1 if wrong and 0 if correct. Then \(d=y(1-2f)\) is the desired response for this presentation. An answer and a binary correctness flag reveal the correct output bit. Thus this is **supervised** learning. No second answer can be inferred without other information. The receiver has no cue index and needs neither the unmodulated bearing nor the sign of \(t\).

1. The requested center is at relative angle \(\delta=-\arg(dR)\). A turn \(\theta\) will give the requested sign precisely when \(\cos(\theta-\delta)>0\).
2. The first accepted lesson turns by \(\delta\) and sets \(w=\pi/2\). Subsequent lessons intersect the old interval \((-w,w)\), measured about the current clock angle, with \((\delta-\pi/2,\delta+\pi/2)\). Use the principal displacement in \([-\pi,\pi]\). Since \(w\le\pi/2\), another \(2\pi\) translate cannot give a second open intersection.
3. For overlap endpoints \(l,h\), turn by \((l+h)/2\) and set \(w=(h-l)/2\). Otherwise leave the interval alone. The baseline uses a numerical half-width cutoff of \(10^{-10}\) radians. The guarded arm uses 5°. Both choices were fixed before evaluating these starts.
4. In ideal rotation-preserving storage every accepted sign has normalized magnitude at least \(\sin w\) after a write. The real 042 clocks still evolve, so we directly monitor the old signs. This finite trial gives no guarantee for arbitrary new preparations, phase drift or process noise.

The extra scalar and its initially unset state persist between lessons. Its value can itself encode information about earlier associations. For example, at 120° the first two keep/reverse rules leave a 30° half-width when equal and a 60° half-width otherwise. The faces hold the current midpoint. Queries never use \(w\). No prior signal, labels, exemplars or starting reference enter subsequent writes. The evaluator keeps its own schedule and audit data. Repeated scoring checks serialization of the whole receiver before and after every batch.

## First newly completed pair

The [first new-pair success](results/traces.json) is group 0, mask 5, in the order X, Y, Y′, X′. The requested associations in the fixed X,Y,X′,Y′ order are \((-1,+1,-1,+1)\). The new lines are rotated by \(-76.252258^\circ\), unknown to the receiver.

| Lesson | Answer correct? | Center displacement | Applied turn | Half-width after |
|---|---|---:|---:|---:|
| X | Yes | +40.249° | +40.249° | 90° |
| Y | Yes | +60° | +30° | 60° |
| Y′ | Yes | −46.252° | −8.126° | 51.874° |
| X′ | No | −98.126° | −30° | 21.874° |

At the final lesson, \(P=(1.703943,0.268295,2.570280)\) gives \(R=0.284656-1.993577i\). The positive answer is wrong. The overlap runs from \(-51.874^\circ\) to \(-8.126^\circ\). Its midpoint turn reverses X′ from +0.141353 to −0.372565 while keeping the first two signs. After 4,096 further updates the four normalized gains are approximately \((-0.989959,+0.372565,-0.372565,+0.989959)\).

**First conflict.** Group 0, mask 0 requires all four positive. After X and Y the allowed turns are ±30°. Y′ requests \(-136.252^\circ\), whose nearest permitted boundary is \(-46.252^\circ\). The intervals miss by 16.252°. Y′ is refused. The old gains remain near +0.5 and the unwanted Y′ gain is −0.722391. This conflict persists regardless of hold length if the old and new constraints are all retained.

**First noise failure.** Group 7, mask 6 has a feasible half-width of only 0.603098°. The plain interval succeeds on clean signals but fails on the matched 1° sample. The guarded version declines that combination during training.

## Why the ceiling is 512

At any frozen setting, the map of handoff 05 is linear before normalization. For nonsingular \(T\), the sign of the normalized response to a positive unit cue \(u\) is
\[
\operatorname{sign}(C^\top Tu)=\operatorname{sign}((T^\top C)^\top u)
\]
using real two-coordinate notation. Hence all such readers use one homogeneous planar separator. As its normal turns around a circle, each of four distinct cue lines has two sign boundaries. The eight open sectors give eight different assignments. A boundary has an unresolved sign. All 64 draws have distinct lines and each was crossed with all 16 assignments. Exactly 512 assignments fit. The new rule reached that bound in this experiment. This restriction applies to the settled query rule and input family only.

The evaluator checks whether the target-aligned directions fit in one open semicircle using the largest gap between them. Independently, the checker sorts the perpendicular sign boundaries, enumerates the eight cells and recomputes the center of every accepted constellation directly from its entire set of constraints. This second calculation uses evaluator information solely for verification. It checks every true-interval episode, both orderings of the two blocks, the aggregate old and new error counts for every episode at five noise levels, all summary totals for retention and final success, and the full 4 × 4 pairing of target choices per preparation. The reverse-order check is analytic. No extra lessons reach a live receiver.

## Controls and matching

- The evaluator draws 64 independent mirror preparations with separate counters, independent relative offsets and a random common rotation of the new pair, each angle uniform on one turn. The first pair is panel 0 then panel 2 in the cue dictionary. The two lesson orders within each pair are randomized. Each old target pair occurs once with each new pair per preparation. The old block always comes first. A fresh pair is prepared for every method and assignment with the same exogenous settings. There are no competing copies, checkpoint rollbacks or resets inside an episode.
- All methods see the same four signed lessons in that episode, one per line, with \(|t|\in[0.25,0.65)\). Each actual 042 pair settles for 128 ticks, advances one tick after every lesson and takes a 4,096-tick hold after each two-lesson block. This gives 8,324 updates per face, counting the settling step sequence. No new lessons during either hold. Each test uses both signs with independently sampled \(|t|\in[0.75,1.25)\). Angular Gaussian perturbations at 0°, 1°, 3°, 5° and 10° standard deviations use the same normal draws for all matched cases, after learning. They perturb queries only. Thresholds and model choices were not optimized on the test set.
- The fixed and calibrated arms use Handoff 04's reflection on genuine mistakes, \(\pi-2\arg R\). The calibrated arm reuses the external 05 result \(p=-0.1171875,\ q=-0.2435696448143734\). Its earlier offline search is extra preparation, outside the four-lesson budget. The three local arms apply the same reflection, then optionally halve the map along the latest mapped direction. Each shape update normalizes determinant to 1 and is vetoed above aspect 3. This bounds the principal gains between \(1/\sqrt3\) and \(\sqrt3\). The gate uses real errors, reassigned flags or every presentation. Their final four-sign scores were 396, 350 and 349. The latter two change only the shape gate while still reflecting actual sign mistakes.
- The interval arms use the identity input map, with aspect 1 throughout. In the reassigned arm a new balanced permutation replaces the entire feedback channel. Every true arm sees eight wrong flags in each group of 16 at each lesson index, so a pre-shuffled eight/eight tape has the same marginal counts without needing another receiver. Its deviations can change later actual error counts. The unconditional interval variant treats every input as a mistake. The width ablation resets the retained half-width to 90° after every accepted update, keeping actual feedback.
- The explicit two-slot comparator has signed input polarity and addresses X and Y. It reuses X for X′ and Y for Y′, overwriting both. The four-slot comparator has a separate address per cue. They receive the same lesson sequence and one correction bit each time. Their inputs bypass angle noise via explicit identities and signs. They are storage baselines with privileged information. Neither proves that an unlabelled cue can be addressed perfectly.
- The positive-direction monitor runs only on the two true interval variants after lesson two and at every following update. It provides no signal to the receiver. Across the other arms the retention column checks the matched checkpoints. The new-lesson order can matter where constraints conflict. Old gain change is the larger of the two absolute changes in normalized positive-direction gain relative to the first hold.

## Reproduction

Use Node 24.24.0 and a trusted copy of the toy kernel at commit `fe00eb9935ff9995c86b73e4d09910d87ce40cc9`. All scripts use Node's built-in libraries. From this folder run

```text
node check.mjs results
node experiment.mjs ../../.. rerun
node check.mjs rerun
```

The first command checks the stored evidence without the toy repository. The latter two run and verify a separate full reproduction. Pass another checkout path as needed. The test uses the Lab's portal-math, portal-gate-math, portal-mirror, portal-panel, cube-math, supporting imports and 043 geometry JSON. [design.json](results/design.json) stores the seed, presentations, offsets, input lines, flags for sham arms and noise draws. The two actual local runs agreed byte-for-byte on design, per-episode, noise and summary CSV/JSON files. A further example was added to the trace output only. No application or repository file is written by the experiment.
