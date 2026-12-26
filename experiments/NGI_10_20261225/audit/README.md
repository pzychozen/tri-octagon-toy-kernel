# Four surprises and what they tell us

**The fourth surprise can flag a present disagreement. It cannot reveal how long the change will last.** In 425 fresh paired histories the fourth surprise landed on the fourth affected visit. The old sign opposed the adviser's hidden direction in all 425. On the very next visit, keeping that sign would disagree in 425 of 425 lasting reversals and **zero of 425** restorations. Every observable through the fourth visit matched across those two branches.

[History 9](example.json) illustrates the distinction. A's signed score fell from +0.944 to +0.139 across visits 47–50 (zero based). Three successful arrivals while opposing A contributed three of the four surprises. The learner knew the arrival on the selected route. The grader alone had the other route, the switch time and the adviser's true reliability.

## Raw replay

[audit.mjs](audit.mjs) reconstructed each score from zero using recommendations, chosen roads and outcomes. It checked requests, prior alarms, decisions, arrivals, predictions, signed errors, both scores and avoidable mistakes against the [surprise](../../NGI_09_20261225/evidence/surprise.csv.gz) and [relay](../../NGI_09_20261225/evidence/relay.csv.gz) logs. All 114,688 policy rows passed. The largest numeric discrepancy was below 5.01 × 10⁻¹¹ after logging to ten decimal places.

| NGI 09 policy | Visits | Checks | Avoidable errors | First 16 changed A visits |
|---|---:|---:|---:|---:|
| Phase with prior alarm | 32,768 | 7,072 | 1,444 | 193 |
| Two numerical scores | 32,768 | 7,072 | 1,444 | 193 |
| Uncertainty only | 32,768 | 3,443 | 1,573 | 336 |
| Spring relay | 8,192 | 1,799 | 366 | 46 |
| Rounded numerical control | 8,192 | 1,799 | 366 | 46 |

The 129 fewer errors cost 3,629 additional checks. Break-even is 129/3,629 ≈ 0.03555 errors per check. Comparing whole policies includes their different later observations. This difference cannot label the value of any one check.

## Sharp bound under the recorded rule

The [learner](../../NGI_09_20261225/learner.mjs) and [coexistence controller](../../NGI_09_20261225/together.mjs) use the following conventions. Write a for advice, r for selected road, Y for its arrival bit, b = ar(2Y−1), x for the stored signed score and q for the received forecast.

* Inspect if |q| ≤ 0.32 + 10⁻¹² or that adviser's previous surprise is latched. Without a check, follow when q ≥ −10⁻¹².
* Forecast p = (1 + arq)/2. Latch a surprise when |Y−p| = (1−bq)/2 > 0.60 + 10⁻¹². Update x′ = (7x+b)/8 on **every** addressed visit. Each adviser has its own streak. The simpler pilot comparisons yielded the same flags on the replayed rows.
* With q = x, each surprise requires opposite evidence and m = |x| > τ = 0.20 + 2 × 10⁻¹². The updated magnitude (7m−1)/8 stays positive, so the sign persists. After j such visits mⱼ = (1+m₀)(7/8)ʲ−1. Four require m₀ > (1+τ)(8/7)³−1 ≈ 0.791254. Even starting at 1 leaves at most 353/2048 = 0.17236328125 after four. Starting at 1 with opposing evidence attains four.
* On a clean spring, j = round(255(1+x)) and q = j/255−1. Testing both evidence signs at all 511 levels confirms b(j−255) ≤ −52 for a surprise. Thus the magnitude boundary is 51.5/255 ≈ 0.201961, included on the positive side and excluded on the negative side under exact half-up rounding. Floating-point arithmetic may shift a tie. The update still uses x. The same maximum of four is attained. The initial magnitude boundary for four rises to ≈ 0.794181. Starting at +0.201 loses the first alarm with quantization and starting near +0.792254 loses the fourth.

For bounded forecast error |q−x| ≤ δ and absolute error ε per stored update, a sufficient condition is

    δ + 3.310546875 ε < 0.20 − 353/2048.

Here 3.310546875 is the sum of powers 0 through 3 of 7/8. Every surprise then implies m > 0.20 − δ > 0.17236, opposed evidence and a nominal updated magnitude above 0.0258. Even the largest allowed write error (<0.00835) preserves the sign. Propagating the four errors gives the displayed bound. This assumes |x₀| ≤ 1 and includes all read, write and intervening drift in the error budgets. A +0.03 forecast bias, a +0.01 score error at each write or one skipped write can each allow five. The [computed traces](results.json) show separate counterexamples. This is an algebraic argument with executable checks, without Lean certification.

## Fresh paired test

The original [landscape](../../NGI_09_20261225/world.mjs) ran with seed 64130987, 2,048 histories and two advisers with 128 visits each in four matched worlds. The unrounded numerical control named `two` implements the one-surprise policy with two scores. The participant received fixed identifiers, current source and advice, then its selected road and that road's outcome. A paid cue determined the checked choice. The grader computed wrong direction from **pre-update** x times (quality−0.5) < 0. The labels in the following tables belong only to the grader.

| Streak reaches | Original phase | Fresh lasting reversal |
|---|---:|---:|
| 1 | 193 / 3,985 | 2,909 / 62,696 |
| 2 | 145 / 664 | 2,209 / 10,091 |
| 3 | 83 / 148 | 1,480 / 2,350 |
| 4 | 33 / 34 | 585 / 650 |

| Fourth surprise, A and B pooled | Wrong direction | Fraction | 95% history bootstrap |
|---|---:|---:|---:|
| Lasting reversal | 585 / 650 | 90.0% | 87.7–92.4% |
| Restore after four | 501 / 578 | 86.7% | 83.9–89.5% |
| Restore, both roads fail on next four A visits | 501 / 650 | 77.1% | 73.8–80.3% |
| Unchanged | 0 / 68 | 0% | All resamples zero |

B stayed fixed. In the lasting branch A accounted for 585/608 wrong directions at the fourth surprise and B for 0/42. The outages preserve the hidden advice label even when either road fails, so wrong direction and avoidable road errors measure different things. Each world used the same 2,000 whole-history bootstrap draws. The intervals describe simulation variability. The zero count leaves uncertainty about rare events.

The code checks every matched prefix, including 16,384 affected A comparisons against the lasting branch, and all unaffected B visits. The opening 425 cases select the fourth affected visit using a hidden timestamp. This subset demonstrates indistinguishability. A live controller cannot select it. A paid check can provide new evidence on a subsequent visit.

## Verify

From this directory, in Command Prompt, with the original NGI 09 and companion toy checkout in their sibling directories, run

```cmd
conda activate torment
set TEN_AUDIT_VERIFY=1
node audit.mjs
```

Clear the variable with `set TEN_AUDIT_VERIFY=` to regenerate locally. Verification compares [results](results.json), [per-history counts](histories.csv), [every fourth event](fourth.csv) and the [paired trace](example.json) byte for byte. Fresh tests used the scalar control. The physical relay results above came from the archived observations.
