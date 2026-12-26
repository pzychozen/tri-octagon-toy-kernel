# Six openings, one unknown starting point

**The six openings can convey which panel came first and the direction of rotation, provided the sender marks the two halves of the turn by modulating speed differently.** Repeating the same three durations leaves all 1,440 tested starting configurations ambiguous. Applying the proposed double-angle relation alone still leaves 264 ambiguities. Halving the depth of the second modulation resolves all 1,440 in this test. So does a known reference at the same reduced depth.

These are controlled experiments using the existing finite shell, gate and 042 spring. Timing modulation, sector addressing, registration, the harmonic operation and the receiver's comparison are explicit experimental rules. Nothing here establishes a new native dynamic, a physical motor, an absolute orientation in space, or permission to edit memory.

[Live code](six.mjs) · [Grader](study.mjs) · [21,456 records](study.csv) · [Summary and examples](study.json) · [Viewer data](demo.json)

## Where the six labels come from

At the fixed inner scale $(1+\sqrt3)/3$ each 60° sector has one contact interval covering its middle 30°. The binary aperture alone repeats six times. The **oriented inner basis** carries more information. In [the local reader](orientation.mjs), project the three rotating basis axes on the normal of fixed panel 0. The projections are proportional to $\cos\theta,\cos(\theta+120°),\cos(\theta-120°)$. The rank changes only at multiples of 60°.

| Sector in positive order | Largest to smallest | Middle axis | Assigned channel | Active arc IDs at center |
|---|---|---|---|---|
| 0 | X Z Y | Z | A | 2, 14 |
| 1 | Z X Y | X | B | 10, 19 |
| 2 | Z Y X | Y | C | 3, 17 |
| 3 | Y Z X | Z | A′ | 1, 13 |
| 4 | Y X Z | X | B′ | 12, 21 |
| 5 | X Y Z | Y | C′ | 6, 20 |

The comparison $Z>Y$ selects the first half. The middle projected axis selects the panel under the declared correspondence Z to A, X to B and Y to C. [The geometry test](labels.mjs) checked 36,000 interior poses and rejected all six boundary ties. The transmitter samples a one-sided orientation 0.0001° inside the sector while the gate is closed. The pose already needs labelled axes and the sender must be able to implement the speed profile. The receiver sees only six consecutive pulse lengths. It gets no axis, velocity sign, first-sector label or actual period.

## What each half of a turn carries

Reuse the [NGI 08 speed law](../../NGI_08_20261225/spin-and-reply.md) for a sweep period $T$. The message $w$ is the current relative phase in the sender. For $\alpha_j=0°,120°,240°$ the three durations are

$$
D_j=T\left(\frac12-\frac{a}{\pi}\cos(w-\alpha_j)\right),\qquad
D_{j+3}=T\left(\frac12-\frac{b}{\pi}\cos(v-\alpha_j)\right).
$$

Here $a=0.75$. The original tie uses $v=2w+30°$ and $b=0.75$. The proposed variant keeps $v$ and sets $b=0.375$. Multiply two unit panel harmonics and rotate the result by 30° to implement the tie. Neither face is rewritten. The equally priced reference uses $v=30°$ and $b=0.375$. Each half sums to $3T/2$, hence $T=\sum D/3$ irrespective of order.

A fixed permutation of **two already separated triples** acts on each recovered phase by $\psi=\sigma w+\alpha$. Then $\psi_2-2\psi_1=\sigma\,30°-\alpha$ modulo a turn, giving six distinct labels. But a listener starting anywhere in six consecutive openings must distinguish **twelve** possibilities, including a start in the second triple and motion in reverse. At $w=-30°$ the equal-depth triples coincide. At $w=90°$ a three-sector shift yields the same durations as a normal start at $w=210°$. Even a perfect measurement cannot resolve these cases by duration alone.

The listener tries all twelve inverse orders, reads $w$ from the first harmonic of the candidate first triple and checks all six predicted counts. It accepts only a unique fit. It also requires a plausible period and a resolved harmonic. The per-count tolerance is four ticks, or 5.5 for the equal-depth tied control because the second harmonic varies twice as quickly. Results are scored against the first slot, actual spin sense and a 2.247° angular tolerance. The angular error uses the tighter unrounded bound below.

The live simulation integrates the speed law in each complete sector by inverting its monotone time function. Reverse traversal samples the same spatial profile from the opposite end. The gate predicate alone activates the spring. All four triads evolve in Z mode with clamped accumulators. Both clocks' local bearings stayed within $10^{-14}$ rad of their expected values including imposed slips. A nominal turn takes 900 updates and the listener budgets **960 updates** for ±5% timing variation and start delay. The burst begins and ends at closed positions. Starting with a partial, clipped pulse or pulling six pulses out of undelimited continuous traffic would require additional handling. This model admits instantaneous changes in angular velocity.

## Why a four-tick cutoff works under a fixed ordering

This conditional argument covers any phase with an unchanged common sector period $142.5\le T\le157.5$, all six pulses correctly segmented, and absolute length error at most one update per pulse. It applies to the half-depth and known-reference variants only.

1. The period estimate differs from $T$ by at most two. The first harmonic magnitude before sampling is $3aT/(2\pi)$. Three errors in $[-1,1]$ on unit vectors at 120° have resultant at most two. Hence the angle error is bounded by $e=\arcsin(2\pi/(1.5a\cdot142.5))=2.24619°$ rounded up.
2. Both triples have phase derivative at most $aT/\pi$ in ticks per radian. The true ordering's maximum residual is at most $1+2(1/2+a/\pi)+159.5ae/\pi<4$ using radians in that expression.
3. [An integer calculation](separation.mjs) bounds the distance in maximum norm between the ideal six-vector at any phase and any **other ordering at any phase**. At $T=150$ compare all pairs of integer degrees and all 11 nonidentity cyclic and reversed orders. Signal magnitudes are stored in units of $10^{-5}$ tick. The computation uses the exact rational degree-26 cosine polynomial on $[-\pi,\pi]$ with $\pi_0=3.141592654$. The Taylor remainder is below $4\times10^{-16}$, $\lvert\pi-\pi_0\rvert<10^{-9}$, and argument and scaling errors together are below $10^{-7}$ tick. Including truncation, two integer units per endpoint cover the error. Moving each phase up to half a degree to its nearest grid point costs at most 0.625 tick combined. The resulting lower bounds at 150 are [7.51126 and 9.19023](separation.json) ticks for the tied and known-reference variants.
4. Thus either codebook is separated by more than 7.125 ticks at the shortest period. Even allowing measurement and period error, a different order has residual above $7.125-1-2(1/2+a/\pi)>4$. This is an elementary bound plus a finite integer enumeration. The trigonometric and live physics implementation runs in floating point.

## Failure cases

For the main bank, the initial phase ran from −180° through 177° by 3°. The 12 configurations comprise six starting slots and both directions. A row in the next table is a count of **correct / refused / wrong**. The shorter disturbance banks crossed 48 phases with the same 12 configurations.

| One-turn trial | Tied, reduced depth | Known reference |
|---|---:|---:|
| Stable, 150 ticks per sector | 1,440 / 0 / 0 | 1,440 / 0 / 0 |
| 142.5 ticks, delay 1.36 | 576 / 0 / 0 | 576 / 0 / 0 |
| 157.5 ticks, delay 9.17 | 576 / 0 / 0 | 576 / 0 / 0 |
| Period drifts from −5% to +5% | 126 / 347 / 103 | 127 / 277 / 172 |
| One-slot displacement after three pulses | 0 / 560 / 16 | 0 / 516 / 60 |
| Sender phase jumps 20° after three pulses | 0 / 536 / 40 | 144 / 120 / 312 |
| Local harmonic below threshold | 0 / 576 / 0 | 0 / 576 / 0 |
| Second pulse removed | 0 / 576 / 0 | 0 / 576 / 0 |
| Common turns and noise | 576 / 0 / 0 | 576 / 0 / 0 |

The slip score uses phase at the **start** of the burst. The stale column in the JSON compares to the final phase as well. All 103 incorrect drifting tied results had the correct sector and spin but exceeded the angular bound. The weak case attenuates the sender's sensed magnitude by $10^{-15}$ before the threshold. Noise up to 0.0001 is added to the receiver's residual with threshold 0.0002, alongside common pair rotations of 0.987 radians at each sector. Count variation alone says little about safety outside the timing premises.

The separate registered-triple test uses the same six panel permutations on each half, then changes the second permutation only. All three rules passed 360 fixed-order trials each. Of 1,800 changed-order trials the reduced-depth tie accepted 1,224 wrong interpretations and the reference accepted 1,800. This is an explicit rewiring fault, distinct from ordinary spin reversal. The doubled phase cannot by itself authorize an edit.

An independent aligned [NGI 08 permission slot](../../NGI_08_20261225/link/radio.mjs) costs 25 more updates. Each of 1,440 controls tested YES, NO, a blocked YES and a NO replaced by count 21. All substituted NOs passed as YES and all blocked replies withheld permission. No grant was used to write memory. This study does not combine the six durations with the three-opening echo.

## Reproduce

Run in this directory with Node 24.24.0 and the same sibling checkouts. The check regenerates and compares five outputs.

~~~cmd
conda activate torment
node labels.mjs
node separation.mjs
node demo.mjs
node study.mjs
node check.mjs
~~~

An early grader used overlapping preparation IDs on the 3° and 7.5° grids. This assigned an incorrect target to 30 timing-offset examples per method. The final version separates the IDs, verifies the prepared phase independently for every trial, and regenerates the records from scratch. The modulation choice was selected after examining candidate separations. These are deterministic coverage checks, with no claim of independent random population samples.
