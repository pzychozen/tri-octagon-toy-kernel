# NGI 26 · Delayed letters and the seven-triad replay

**A routing sign survived 700 ticks of identical incoming traffic on seed 115100.** The sign and all three timing marks fit together in the previous seven auxiliary triads. This required a new joint interpretation of the counters, with a measurable loss of error detection. All native 047 trajectories were precomputed and read only.

## What the one-letter edit changed

A lower launch earns a point only when it flips the live upper pole and the corresponding return is heard. The lower endpoint multiplies its routing sign by −1 on a heard match to its own active pin. With A, B, C numbered 0, 1, 2, the next destination is the active pin minus that sign, modulo three. During playback both branches see the same incoming symbol at the same active pin. Their signs are multiplied by the same factor, so opposite signs persist.

At tick 783, the lower clock either withholds or takes the first spare attempt after excluding all three reply delays. The recorded A emitted at 1273 reaches lower A at 1293. Replacing it with C preserves the contact and omits one sign reversal. This is a selected intervention on the signal. The donor's stored signs and other playback letters are fixed.

| Playback at 1293 | Withhold | Retry | Difference |
|---|---:|---:|---:|
| A as recorded | 30 | 100 | +70 |
| Substitute C | 103 | 27 | −76 |
| C, then restore only the immediate lower sign | 30 | 100 | +70 |

For **each fixed decision**, the A and C histories have identical launch times across 5,000 ticks. The prior openings, last-contact times and surviving hypotheses also agree. The lower destinations change. The next observed letter and productive grade first differ at 1723. Restoring the original sign requires access to the unedited branch in this diagnosis. A forecast at 783 cannot distinguish the two recordings through 1292.

[Trace](trace.csv) separates local tick, active pin, heard letter, latest contact, surviving mask, sign, candidate target and send decision. A missing pin or letter is −1. The upper fields refer to the candidate outward arrival at tick t + 20. Arrival source and productive grade refer to the current incoming observation. Grader fields are excluded from the decision.

## How the sign fits

Use the NGI 25 differences between counters 0, 5, 2 respectively and counter 1, modulo three. Counter 2 moves with counters 3 and 6 to protect the existing lesson differences. Each change advances the selected counters by four or eight modulo twelve. Their original drive is periodic every four ticks. The three binary exclusion digits a, b, c use 0 for a surviving delay and 1 for an excluded delay.

| Sign | Condition | Stored digits |
|---|---|---|
| Positive | Any | a, b, c |
| Negative | a = b | 2, b, c |
| Negative | a ≠ b | a, 2, c |

If the first digit is 2, copy the second into the first. If the second is 2, complement the first to restore the second. Reject both equal to 2 or a third digit of 2. The sign is negative exactly when a valid word contains 2. At fixed mask every sign reversal costs one counter change. This spends 16 of 27 combinations without an external sign reference. The legacy NGI 25 reader rejects all eight negative words. Feedback still uses a 20-bit eligibility record under fixed parity, plus contact and retry timers. [Codebook](dictionary.csv) · [Executable](signed.mjs)

The packed controller reads these counters before each action and advances all seven portal triads through real free updates with accumulators off. Its separate scalar control stores the same sign and mask and checks eligible ticks directly. Both simulators receive the same exogenous schedule. All 88 paired runs matched on launches, contacts, signs, destination, opening history, remote letters and productive grades. Unforced runs also agree with the NGI 25 controller. The 88 tests include repeated fixtures, choices and interventions.

- [128 of 128 stored words](durability.csv) survived 4,096 disconnected updates and undo across eight initial fixtures from the inspector and voting layouts.
- [88 of 88 full runs](protected.csv) passed protected reads, another 4,096 idle updates and strict undo of the earlier correction. Untouched controls underwent the same timing and undo. The maximum angular discrepancy was below 2 × 10⁻¹⁵, the maximum dynamical discrepancy below 4 × 10⁻¹⁶ and the restored map error below 7 × 10⁻¹⁶. The extra sign belongs to the auxiliary routing observer. No independent native oscillator memory follows from these checks.
- [Both original and eight fresh sign exchanges](swaps.csv) exchanged all later routing and grade sequences. Earlier rewards stay with the original branch. For 115100, the interval from 1023 inclusive to 1723 exclusive contains 118 identical contacts. Three fresh cases have **zero** contacts during playback. In those cases the exact last-contact times differ at exchange, but both have expired under the 24-tick rule. Only four of the eight fresh cases have different later totals.

### Price of the extra bit

Across [96 coordinated slips](faults.csv), 24 were detected, 40 silently changed only the timing marks, 16 changed only the pole and 16 changed both. These tests apply +4 or +8 to one of the three assigned groups over all 16 words. They are equally weighted fault cases.

[Exhaustive search](packing.mjs) retained the eight original positive words and required each paired negative word to differ in exactly one group. Its changed digit must be 2 or it would collide with an original word. Of 3⁸ assignments, 828 were injective. Only four codes always use one physical counter. Each detects 24 of the 96 faults. Allowing the third group to move can raise this to 32 at a minimum of 1.5 writes per reversal averaged uniformly over masks. This bound holds for that family and fault test. [Enumerated scores](packing.csv)

## Pilot and controls

The 12 supplied pilot outputs were regenerated from the reviewed numerical scripts with local imports and output checks. The same prepared inputs were reused for verification. The first two examples are diagnostic selections.

- [Two trajectories](two.csv) · [single letter](single.csv) · [epoch shifts](twins.csv) · [gate removals](gates.csv) · [erasures](erase.csv). Among 252 upper gate removals for 115100, three reversed the sign of the outcome. None of 620 tested changes to a later playback boundary did so.
- [Spare retry forks](forks.csv). Of 6,144 histories over 128 new pairs, 685 offered the extra attempt. Aggregate productive differences were +21 at 40 ticks, +31 at 120, +49 at 480 and −132 at the end. Omitting pair 235138 / 245138 changed the last figure to +4. Net points changed from −153.33 to −17.08 after the omission. A launch costs 0.01 and a paid retry another 0.02.
- The standardized one-trial study has different eligibility. It nominates a quiet opportunity at or after 192 ticks and disables later discretionary retries. [Training](train.csv), [tuning](tune.csv), [held-out](test.csv) and [other donor](other.csv) each record both branches for grading. Only the assigned local outcome trains the retry model. The timing classifier uses schedule labels during calibration. [Horizon results](horizons.csv) · [scores](scores.csv). On 5,522 standard held-out trials the 120-tick learner gained 43.23 points against withholding, versus 42.93 for the equal-cost permutation average. Removing its best pair left −14.03. Equal-cost shuffling uses realized charges retrospectively.

## Reproduction

In a Conda-enabled Command Prompt from this folder, use Node 24.24, NumPy and SymPy 1.14. The NGI 25 forecast helper and NGI 23–25 dependencies are included in the checkout. Pass the repository path before the sample path for the signed register. Omitting --write verifies existing tables. Add it to each numerical script that produces tables when regenerating. Use --reuse on the preparation command only for trusted identical samples.

~~~cmd
conda activate torment
set "OPENBLAS_NUM_THREADS=1"
set "SAMPLES=%TEMP%\ngi26-%RANDOM%-%RANDOM%"
python -B prepare26.py "%SAMPLES%"
node bridge.mjs "%SAMPLES%"
python -B measure.py
python -B strain.py
node signed.mjs ..\..\.. "%SAMPLES%"
node packing.mjs
cd ..\..\..\lean
lake env lean TriOctagon\SignedPins.lean
~~~

[SignedPins.lean](../../../lean/TriOctagon/SignedPins.lean) checks six statements on decoding, uniqueness, one-counter reversal, equal observations and counter arithmetic. Numerical trajectories and the enumeration are separate executable tests. [The independent symbolic strain script](strain.py) checks the local matrix and polynomial identities from the pilot.
