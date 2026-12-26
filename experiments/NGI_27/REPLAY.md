# NGI 27 · Replay of the supplied pilot

**The later evidence improved forecasts. The extra retries had no reliable advantage over an equally frequent random policy in either new cohort.** This audit covers the supplied simulator and its recorded inputs. Experiments on buying evidence after withholding an action are separate.

## What the clocks could know

[The witness checks](pilot/audit27.py) reproduced the same two counterexamples from pair 275193 and 285193. In both, the lower clock has an offer at tick 347. A retry costs 0.03. A point requires the upper partner to reverse live and the resulting return to be heard. Replaying the same letter can leave the lower observer with the same experience and a different score.

* Mixing the playback boundaries 366 and 369 equally gives an initial live reversal probability of ½ under retry. Mixing 367 and 369 equally gives probability 1. Both experiments yield expected net gain +0.97. Even the recorded scores and local histories under each action have matching laws.
* Population P uses boundary 369 with probability ¼ and 498 otherwise. Q replaces 498 with 499. In this second comparison the complete local letters and bills have matching laws under both actions. At 498 and 499 even the upper routing signs and outgoing letters match across schedules for each action. A hold receives one more point in the latter schedule, although C reaches the lower side at 517 in both. The expected gain from retry is +0.47 in P and −0.28 in Q. Watching the first reversal alone cannot distinguish these worlds.

The second example limits what a passive sensor reading only the matched histories could learn. A trusted report of live credit would expose a new observable. Both conclusions depend on the specified score and schedule family.

## Recalculated results

[Training](pilot/generate.py) assigned 6,138 retries and 6,144 holds by independent fair coins. Only the realized action score enters training. [The predictor](pilot/fit27.py) uses lower history at decision time. A baseline fitted on other pair folds also uses a future opportunity count fixed by the recording and calendar, solely to center the training target. The learner gets neither the unchosen outcome nor the grade tables. The held-out evaluator can inspect both outcomes.

| Pool | Pairs with offers / total | Offers | Predicted retries | Net vs hold | Expected random net at same rate | Net excluding best pair |
|---|---:|---:|---:|---:|---:|---:|
| Same pairs, new calendars | 91 / 96 | 2,150 | 697 | −156.99 | −162.71 | −176.89 |
| Grouped development | 29 / 32 | 613 | 189 | +31.62 | −12.08 | +14.47 |
| Fresh I | 239 / 256 | 1,437 | 473 | +53.16 | +35.02 | −14.69 |
| Fresh II | 232 / 256 | 1,405 | 463 | +18.52 | −13.79 | −44.26 |

These are totals for each pool. [The scorer](pilot/score27.py) also resamples whole pairs 10,000 times, keeping all settings together, holding the fitted rule and random probability fixed and retaining zero-offer pairs. In points per 1,000 eligible offers, the 95% bootstrap intervals for the excess over matched random were [−102.59, 136.47] and [−66.57, 121.99] on Fresh I and II. The single-pair exclusions above remove 427315 and 447238 respectively.

The +120 revision forecasts the same +121 through +480 interval as the initial forecast. Traffic root mean squared error fell from 19.94 to 15.21 on Fresh I and 20.08 to 17.04 on Fresh II. Productive arrival error fell from 7.91 to 7.44 and 8.02 to 7.64. **Estimating the net gain of an individual retry was harder.** The learned estimator had errors 5.94 and 5.18, worse than the constant zero prediction at 4.52 and 3.42. All observations come from the same simulation family.

## Reproduce

The input NGI_27.md had SHA-256 `028a8d623aa4cd555774f97925d3bb6adbf0b0781aac46e463baed4c29bc8b74`. The ten code and recording blocks are in [pilot](pilot). Two clean local executions reproduced all 18 CSV files byte for byte against each other and the reported counts and scores to displayed precision. The handoff did not provide external CSV hashes. The replay used Python 3.11.15, NumPy 2.4.4 and one BLAS thread. The supplied study used Python 3.12.16 and NumPy 2.3.5. Last digits of floating-point predictions may vary.

From this study directory in a Conda-enabled Command Prompt, the first check reads the supplied tables. The remaining commands regenerate and overwrite those tables. Run without Python optimization.

~~~cmd
conda activate torment
set "OPENBLAS_NUM_THREADS=1"
set "OMP_NUM_THREADS=1"
set "MKL_NUM_THREADS=1"
python -B replay_check.py
cd pilot
python -B audit27.py
python -B generate.py develop final
python -B fit27.py calendar grouped fresh repeat
python -B score27.py calendar grouped fresh repeat
python -B extra27.py
python -B ..\replay_check.py
~~~

### Independent native recording check

Using [the 80ba94c Lab](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/80ba94c73712574b846d0ab847dd61b430cce5c2) and the NGI 23 drift and NGI 24 listening readers, I regenerated 1,026 native trajectories in a scratch folder. The 5,000-byte pin and reach records matched exactly for the reference pair starting at 275204 and all 512 new pairs. SHA-256 of their concatenated decoded bytes in pack order was `28a9c41d1c8f3f47b13308e96fdf6663b6afbfdbdbdb537592db5ff90f944399`. This compares the compressed observational representation after decoding, without asserting bitwise identity of the full oscillator states. The other 128 original pairs were read from the supplied recordings.

Optional regeneration uses Node 24.24.0 and a checkout containing the earlier readers. From the pilot folder in that checkout, use a fresh scratch copy so prepared.bin and raw recordings remain outside the repository.

~~~cmd
set "ROOT=%CD%\..\..\.."
set "REPLAY=%TEMP%\ngi27-%RANDOM%-%RANDOM%"
mkdir "%REPLAY%"
for %f in (native27.py pack.mjs tapes.py clock27.py fresh.b64) do copy "%f" "%REPLAY%\"
cd /d "%REPLAY%"
python -B native27.py "%ROOT%" recordings
node pack.mjs "%ROOT%" recordings
python -B tapes.py
~~~
