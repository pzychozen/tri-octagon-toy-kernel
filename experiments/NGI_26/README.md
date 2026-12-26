# NGI 26 · When the two clocks disagree

[Open the local replay](Echo.html) · [One-letter intervention](pilot/README.md) · [Learning and possible futures](futures/README.md)

**The inner clock can keep its original expectation while the outer clock revises its own.** On 5,563 held-out histories this improved the prediction of the next local route from **69.76% to 82.73%**. Whether the extra launch was worth paying for remains uncertain after all three reply delays have been excluded.

Try the replay at 783, 1293 and 1723 on seed 115100. Compare the original A with a substituted C and then restore only the routing sign. All three readings at 783 are consistent with what the clock knew. A single letter arriving 510 ticks later changes the productive benefit of the attempt from +70 to −76. Restoring just the sign returns it to +70. We know where this happened because we controlled the intervention. An observer living through one recording has much less evidence.

## What the inner and outer records measure

At the decision the learner chooses a forecast for its assigned action. It predicts the first destination A, B or C, or silence, over ticks +481 through +600. The inner record stays fixed. The outer record can change at +120, +240, +360 and +480, using only earlier local contacts. All revisions address **the same future window**. No future observation or alternate history selects a warning.

The fitted tables use 11,355 assigned training histories. In the standard held-out set silence alone scores 69.91%. Among the 1,674 windows where a launch actually occurred, the accuracy of choosing among the three pins rose from 49.52% to 65.11%. This latter score uses the grader's knowledge of launch occurrence. The controller must still predict silence.

For the latest eligible contact, these rules select at most one warning per history. “Corrected” means a wrong prediction became right. “Lost” means a correct prediction became wrong. In the remaining warnings both predictions were wrong. A missed error is an initially wrong forecast that produced no warning.

| When to flag a different route | Warnings | Corrected | Lost | Both wrong | Missed errors | Net correct |
|---|---:|---:|---:|---:|---:|---:|
| First disagreement | 1,457 | 705 | 183 | 569 | 408 | +522 |
| First lead of at least 0.25 over original choice | 1,276 | 688 | 100 | 488 | 506 | +588 |
| First disagreement with distance at least 0.5 | 1,310 | 689 | 114 | 507 | 486 | +575 |
| Two consecutive checks agree on a new choice, second freshly revised | 611 | 352 | 36 | 223 | 1,107 | +316 |
| Use the final check at +480 | 1,409 | 877 | 156 | 376 | 429 | +721 |

Of the first warnings, 269 appeared at +120, 368 at +240, 450 at +360 and 370 at +480. A first warning dates a change of mind. Its cause could be older. Requiring confirmation spared many good forecasts at the cost of missing more errors. In the 697 post-exclusion histories the last check corrected 205 and lost 27. Those histories share seed pairs with the standard test.

[All four contact rules](disagreement.csv) · [Individual warnings and outcomes](decisions.csv) · [Scoring code](compare.mjs). The outcomes use 0 for silence and 1, 2, 3 for A, B, C. Warning tick 0 means no warning. These are exploratory comparisons. No update changes the already executed action.

## A distance in the three-pin geometry

For pin probabilities $a,b,c$, set $m=a+b+c$, $x=a-(b+c)/2$, $y=\sqrt{3}(b-c)/2$. The fourth probability is $1-m$. Between two records the squared distance is

$$
D^2=\frac{4(\Delta m)^2+2((\Delta x)^2+(\Delta y)^2)}{3}.
$$

This is exactly the sum of squared changes in all four probabilities. The mass term catches a change in the chance of silence even when the three pins stay balanced. The scalar and geometric distances agreed over 100,160 comparisons. The same 120° frame appears in the [three-pin fluid calculation](https://github.com/pzychozen/navier-stokes-three-pins). The observables and dynamics differ.

For each forecast component the discrepancy splits as

$$
\text{outcome}-\text{initial}=(\text{revised}-\text{initial})+(\text{outcome}-\text{revised}).
$$

The first term is the revision the clock could make in time. The second is its remaining error. Both terms can contain model error. Neither identifies the value of the action. [Four Lean lemmas](../../lean/TriOctagon/TwoClocks.lean) check the coordinate inverse, distance, decomposition and the limitation of choosing between indistinguishable histories. [Six further lemmas](../../lean/TriOctagon/SignedPins.lean) concern the routing register. These proofs cover the named mathematical statements. Statistical results come from simulation.

## What should Ryuki learn?

Keep separate records for an expected route and a worthwhile intervention. In this experiment the last-flip update reduced local flip prediction loss from 0.1741 to 0.1051. Scoring that same probability against productive remote returns made loss rise from 0.1224 to 0.1670. A local reversal can predict what the clock will do next while misleading it about its effect on a partner.

We evaluated 97,408 paired continuations. On seed 115100 the average advantage at decision time was only +0.30 productive returns with Monte Carlo standard error 0.30 under the specified schedule distribution. Across 697 fresh eligible histories the retry policy's estimated total after charges versus holding was −0.69 points using resampled futures, with a seed-pair bootstrap interval of −22.41 to +20.45. A dependable reopening advantage remains unestablished. A next test could randomize retries prospectively and train on a delayed, independently verified return while tracking the local predictor separately.

**Scope.** The two forecasts are explicit digital records using pin coordinates. The routing sign and three exclusion marks separately fit in seven existing auxiliary triads, with only 24 of 96 tested counter slips detected. There is no evidence here of spontaneous forecast storage in the native dynamics. This standalone experiment reads the original trajectories and leaves the native kernel unchanged.

## Reproduction

Start in this directory with Node 24.24, NumPy and SymPy 1.14. The pilot and futures experiments use one sample directory. The scripts check the archived tables by default. To regenerate, append `--write` to each script that produces numerical tables and the viewer builder. To check just the saved comparison and offline replay, run the last two Node commands from this directory.

~~~cmd
conda activate torment
set "SAMPLES=%TEMP%\ngi26-%RANDOM%-%RANDOM%"
set "OPENBLAS_NUM_THREADS=1"
cd pilot
python -B prepare26.py "%SAMPLES%"
node bridge.mjs "%SAMPLES%"
python -B measure.py
python -B strain.py
node signed.mjs ..\..\.. "%SAMPLES%"
node packing.mjs
cd ..
python -B futures\prepare.py "%SAMPLES%"
node futures\ensemble.mjs "%SAMPLES%"
node futures\forecast.mjs "%SAMPLES%"
node futures\precision.mjs
node compare.mjs
node build.mjs
cd ..\..\lean
lake env lean TriOctagon\SignedPins.lean
lake env lean TriOctagon\TwoClocks.lean
~~~
