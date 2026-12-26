# NGI 22 · Reading the upper side from below

[Open the replay](Recovery.html) · [Missed encounter](Recovery.html#896) · [Mirror mathematics](mirror/README.md) · [Timing faults](jitter/README.md) · [Original pilot](pilot/README.md) · [Lean proofs](../../lean/RECOVERY.md)

**Yes, the lower side can recover much of the upper history.** Three pin histories and the signed channel areas available at the lower receiver identified 124,793 of 128,069 departure gaps and 60,277 of 81,897 upper reversals. The observer made no wrong calls in these runs. It left 3,276 departure gaps unresolved. Every upper contact observation was withheld throughout.

The experiment concerns 047 Exchange. A return is evidence about one earlier route. A protected message, the sender's identity and the reason a message was rejected are separate questions. The computations run outside the native kernel. No new exchange or retention mechanism has been added to it.

## See the difference in one run

Open the replay or choose **Cube geometry → Pin clocks → Arrival pins → Missing events** in a fresh local Lab. The first tab shows seed 15100. The top contacts are hidden. A checkbox reveals the true exit and turn for grading only.

1. Select **914**, then **Pins alone**. The observer hears lower C. Two upper departures fit.
2. Select **Pins + mirrored packets** and **Now**. The arriving triangle alone still leaves two possibilities.
3. Allow **+14**. Only **upper B at 899** remains and the pole held. This is one of 36,842 original cases resolved by the combination in which neither the pin history at 14 ticks nor the individual packet test gave a single exit.
4. At **1,004**, the lower reader traces an A arrival back to B at 989 and identifies a reversal. At **992** it still declines to choose.

Use **Missing tick 896** for a different experiment. Here both ends can be observed with random losses. At 912 a hold and a reversal both fit the missing lower reading. Tick 913 forces the reversal while all three exit letters remain possible. The hidden record says rejected. The reversal did not encode the verdict.

## Why the pin clocks help

The original pilot applied local consistency checks to 31 neighboring ticks, allowing every upper contact to be missing. It resolved no departures in that condition. The new observer keeps the two possible lower starting signs separate across the entire stream. It keeps the possible upper sign for each branch. A consistent choice of lower starting sign has implications across many round trips.

Number A, B and C as 0, 1 and 2. All pin arithmetic is modulo three. The standard geometry alternates lower and upper opportunities. A local reversal coincides with an incoming letter equal to the nearest letter. At 82° reach each contact has one or two candidates. In an overlap the change reading tells which letter arrived. This assumes reliable surviving lower contacts, including their change bits. A missed lower reversal breaks that premise.

For a lower observation at time t, use three events in order.

| Time | Consequence |
|---|---|
| t − 30 | A lower contact here launches from its nearest pin b with post-contact lower sign l. It sends to a = b − l. Without a contact, allow an unobserved launch or silence. |
| t − 15 | Let j denote the hidden upper exit. Its pole reverses precisely if the incoming flight exists and a = j. Each possible pre-sign then gives its post-sign p. |
| t | If the lower end hears d, the earlier exit satisfies j = d + p. Keep both signs unless the geometry or the surrounding contacts exclude one. |

Keep every legal combination, then walk backward over up to seven more lower opportunities. This uses up to 14 additional ticks after the return. The 15th tick provides no new lower contact. Before the first possible round trip the upper sign cannot yet have changed. The stored sign possibilities still advance on ticks without a lower observation. Complete and accurate lower readings are essential. Both starting signs are unknown in the main experiment.

The [first implementation](lower.mjs) branches on the initial lower sign. The [independent check](audit.mjs) advances four possible sign pairs and reconstructs supported transitions within the decision horizon. They agree for all 2,304 matched preparation, method and deadline combinations. They share the same lower measurements and geometry tests. This checks the sign logic independently. The forward and backward passes preserve every real trajectory satisfying the constraints. Some mathematically surviving histories may still be impossible in the full model.

### What the mirror contributes

The standard return already contains a normalized, labelled complex triad. Its three signed pair areas reverse under conjugation. Correcting the orientation recovers the ordinary areas exactly. The mirror convention makes them convenient to compare, and supplies **no additional independent measurement**. A common phase turn cancels. A label permutation or a wrong registration can invalidate the comparison.

The [geometry test](mirror/README.md) keeps every possible positive launch magnitude. It compares the measured direction with three 120° sectors and the sign of the upper height. The current normalized lower triad and its own bearing narrow the unknown 12-step clock registration. The incoming triad then excludes some possible departure letters. The [combined reader](combine.mjs) applies that restriction to the pin histories. A unique surviving letter is released. A single surviving transition can reveal a reversal even if the letter remains uncertain.

## Evidence and limits

The original 256 preparations use seeds 15100–15227 and 25100–25227. A third cohort, 35100–35227, tests the same rules on 128 new preparations. Each trajectory has 5,000 ticks. A contact count is not a count of independent trials. All use the standard 30° start, 0.84 scale, 15-tick flight and local flip rule.

| Lower observations | Original exits / 128,069 | Upper flips / 81,897 | Fresh exits / 67,136 | Upper flips / 42,568 |
|---|---:|---:|---:|---:|
| Pins alone, +14 | 26,217 | 15,896 | 13,739 | 8,380 |
| Pins and accepted packets only, +14 | 86,047 | 42,778 | 44,240 | 21,994 |
| Pins and all arriving triads, now | 83,029 | 36,008 | 43,268 | 18,682 |
| Same, +2 | 124,401 | 60,058 | 65,191 | 31,380 |
| Same, +14 | **124,793** | **60,277** | **65,450** | **31,531** |

Every reported answer in this table agreed with the grader. The denominators for flips include reversals whose outgoing packet never reached the lower end. The observer only tries to name an upper event associated with a visible lower return. On the original cohort the +14 reader also identified 62,659 holds. Thus 5,133 of the 128,069 corresponding upper turns were unresolved. Identifying an exit and identifying its transition can succeed separately.

Two extra ticks gave most of the benefit. An additional twelve bought 392 more original exits. The comparison also shows the cost of discarding rejected triads before reading their geometry. The restriction to accepted packets hides their shapes while retaining lower contact times and change readings.

[Aggregate tests](tests.csv) · [Per-seed checks](audit.csv) · [Additional controls](summary.csv) · [Pin-only alternatives](lower.csv) · [Joint examples](joint.csv) · [Viewer records](examples.csv)

## Can the lower clock do it without inspecting a return?

A separate, more assumption-heavy [numerical inverse](rewind.mjs) uses the local normalized oscillator at a lower contact, the exact lower bearing, the time since preparation, registered phase and the 047 trajectory parameters. It receives no incoming triad. The lower pin history still supplies arrival letters and timing. This exploits the fact that both ends sample **one deterministic native trajectory**. It would not justify reconstructing another independent system.

For the normalized local triad w and magnitude κ, write C for half the vector of signed pair areas, θ = (t mod 12) π/6, m = 0.618 cos(3(θ − 0.244)) exp(−0.577 · 0.02t). The horizontal bearing is b. Taking the planar cross product with the observed ray removes the unknown length of the horizontal Z vector. This yields

    κ(1 + κ) = m sin(θ − b) / (Cₓ sin b − Cᵧ cos b).

The reader declines if either numerator or denominator is below 10⁻⁹ in absolute value, if the ratio is nonpositive or the resulting κ is outside (0,4]. A late decaying macro term makes this calculation poorly conditioned. The test uses full floating-point precision unless otherwise stated.

For the historical zero-kick, zero-noise configuration let A = I + 0.6625 D, with the three-channel graph D. For the next state y iterate

    x ← A⁻¹ [ y − 0.003 x ⊙ (k − |x|²) ].

The common eigenvalue of A is 1 and the transverse eigenvalue is −0.9875. On the norm-four ball the Lipschitz factor of this iteration is bounded by 0.003(6.354 + 3·4²)/0.9875 < 0.166. This gives uniqueness of an in-ball inverse when it exists. It does not establish an invariant ball, global invertibility or a floating-point error bound. The program checks convergence at each of 15 backward steps, local magnitude and launch eligibility. It discards angular ties within 10⁻⁶ degrees. An offline check of the 384 recorded trajectories found a maximum norm below 2.933.

| Reading | Original correct exits | Fresh correct exits | Wrong across both |
|---|---:|---:|---:|
| Local normalized triad and bearing, direct inverse | 59,802 | 31,325 | 0 |
| Same with pin histories, +14 | 127,437 | 66,916 | 0 |
| Direct inverse supplied with the full local norm | 128,069 | 67,136 | 0 |
| Direct inverse using bearing rounded to 0.01° | 59,807 | 31,315 | 1 |
| Direct inverse assuming unit norm | 100,668 | 52,837 | 3,401 |

The higher recovery requires more premises. The fresh rounding failure also changed two turn decisions. The exact-input counts are numerical observations, not a robustness guarantee. [Local controls](local.csv) · [Combined controls](model.csv)

## Failure cases

* A [scripted pair](mirror/README.md) gives the same lower observations and normalized packet for an upper C hold and an upper A reversal. Its two launch magnitudes differ. It is a counterexample for the instantaneous geometry and routing rule. It does not claim two native histories coincide.
* Giving the direct packet reader a fixed one-step registration error produced 1,313 wrong exits and 1,619 wrong turn decisions. Registration matters even when the observed relative phases are stable.
* [One-tick timing tests](jitter/README.md) distinguish sensor errors from real travel changes. At this registration 14- and 16-tick travel times miss the opposite opening. Allowing a blocked flight on a silent tick prevented incorrect releases in that test at the cost of coverage.
* The [original replay](pilot/README.md) matched all twelve fault conditions and recovered 12,279 of 37,603 erased reversals. Its variable losses affect both ends. The blackout experiments above assume complete lower observations. Mixing those two faults is an open test.

## Reproduction

From a Conda-enabled Command Prompt in this folder, use the project environment and Node 24.2 or newer. Use a fresh scratch folder for recordings. The pilot script rewrites its three output tables. The other numeric studies compare their outputs by default and accept --write to regenerate.

~~~cmd
conda activate torment
set "SAMPLES=%TEMP%\tri-octagon-ngi22-%RANDOM%"
python -B ..\NGI_21_Spring\prepare.py "%SAMPLES%" --all
python -B fresh.py "%SAMPLES%"
cd pilot
node repair.mjs "%SAMPLES%"
node verify.mjs
node trace.mjs "%SAMPLES%"
cd ..
node jitter/jitter.mjs "%SAMPLES%"
node mirror/mirror.mjs "%SAMPLES%"
node lower.mjs "%SAMPLES%"
node combine.mjs "%SAMPLES%"
node audit.mjs "%SAMPLES%"
node rewind.mjs "%SAMPLES%"
node check.mjs
python -B build.py
~~~

For a local Lab copy, run `python -B build.py --write --lab` then `python -B ..\NGI_21_Spring\build.py --write --lab`. The local Lab serves recovery.html and recovery.js. The optional commands `node browser.mjs` and `python -B lab_smoke.py` exercise the standalone and loopback views in a temporary Firefox profile.
