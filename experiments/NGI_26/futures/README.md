# Two clocks following one decision

**Revising the forecast helped predict the next local route. Reading that prediction as a measure of remote success got worse.** These are two separate tasks. The inner record is the forecast made at the decision. The outer record is its latest revision from local observations. The learner keeps the earlier forecast intact. A separate evaluator tests what other outcomes the same decision could have produced.

[Future summaries](overview.csv) · [Individual prefixes](prefixes.csv) · [Forecast scores](accuracy.csv) · [Retry choices](allocation.csv) · [Paired uncertainty](uncertainty.csv) · [Single-letter example](rolling.csv)

## Hold the past fixed and change the future

The analysis uses the NGI 25 suspension rule. At the first eligible quiet opportunity after all three delays are ruled out, the lower actor either withholds or pays for one spare attempt. Both arms continue responding to recent contacts. Each continuation retains the two native trajectories and pin sequences, flight time, lower parity, upper calendar type and initial mode. Both arms use exactly the same exogenous schedule, including a freshly generated recording of the full donor under that schedule.

One study keeps the schedule fixed through the decision, the other through the next 480 ticks as well. The integer length of the current mode block is sampled uniformly from the original 300–700 range conditional on lasting through the cutoff. Subsequent blocks alternate modes with new lengths in the same range. The parity-compatible upper calendar has opportunities every two ticks. The independent calendar samples spacings 1, 2 and 3 with probabilities 8%, 84% and 8%, conditioning the first spacing on the elapsed time since the last attempted opportunity, even if skipped. Each remaining opportunity has an independent 25% skip chance. This is a specified distribution of future schedules. It does not model all possible external changes. The simulator checks the original actions, contacts, outgoing letters and upper signs through each cutoff in both branches. All histories use a shared tick grid.

| Lower seed | Fixed through | Futures | Productive gain above zero | Loss | Tie | Mean ± sample SD | Range |
|---|---|---:|---:|---:|---:|---:|---:|
| 115100 | Decision | 2,048 | 413 | 263 | 1,372 | +0.30 ± 13.62 | −85 to +93 |
| 115100 | +480 | 2,048 | 1,181 | 857 | 10 | +8.39 ± 30.66 | −103 to +103 |
| 175132 | Decision | 2,048 | 366 | 280 | 1,402 | −2.50 ± 18.79 | −142 to +105 |
| 175132 | +480 | 2,048 | 0 | 2,048 | 0 | −43.29 ± 27.96 | −145 to −5 |

For 115100 the mean at decision time has Monte Carlo standard error 0.30. With 480 more ticks fixed the sampled mean favors trying, while 41.85% of realizations strictly favor holding by productive count. For 175132 the late losses are consistent across this finite sample. The two cutoffs condition on different histories. Conditioning on a particular continuation can increase the spread by preserving a rare branch. These are selected examples.

The independent test used lower seeds 275100–275227 and upper seeds 10,000 higher. Of 6,144 settings, 697 met the nomination rule, spanning 120 pairs. No reply-only history qualified. We sampled 64 paired continuations per prefix and cutoff, reaching **97,408 paired continuations** including the two examples. Under the original schedules retrying at all 697 openings gained two productive returns and lost 18.73 points after charges. This is a separate cohort from the 685 pilot offers.

| Fixed through | Futures | More productive | Less productive | Tied | Prefixes showing both signs | Mean total net change per 697 |
|---|---:|---:|---:|---:|---:|---:|
| Decision | 44,608 | 1,067 | 719 | 42,822 | 76 | −17.19 points |
| +480 | 44,608 | 946 | 707 | 42,955 | 4 | −33.19 points |

The estimated standard errors of the totals from continuation sampling alone are 13.56 and 9.63 points. At the decision, 85 prefixes produced both strictly positive and strictly negative changes after charging the launch bill. The mean probability of choosing differently from the original realized winner was 3.25% with ties assigned to holding. This falls to 0.25% at +480. These counts are sensitive to the number of draws per prefix. The two large tie columns explain why the selected 115100 example gives a misleading intuition about frequency. [Every simulated draw](draws.csv.gz) records the pair of productive totals and change in net hundredths.

## Can a revised forecast tell when a route is changing?

The separate forecasting trial uses one fair pseudorandom assignment at the first eligible quiet offer from tick 192, then disables further discretionary attempts. Before the offer it uses the NGI 25 48-tick retry rule. Ordinary launches continue within 24 ticks of contact. The learner sees one assigned route per training history. It receives the lower clock's local pin, time, received letters and chosen action. It never sees the delay, true future, alternate branch, actual productive score, upper state, calendar label or replay flag. Only histories with the full 600-tick follow-up qualify.

Training uses 11,355 assigned histories from lower cohorts starting at 75100 and 95100, 128 pairs each. Test predictions use fixed tables. We test on 5,563 qualifying standard histories on the new 275100 cohort. The same learned tables also face a different nomination rule on those pairs, the 697 post-exclusion opportunities used in the continuation study. The two tests overlap in seeds. The transfer test is the harder question about reopening.

**Common target.** At launch, estimate the first outgoing destination A, B, C or no launch over ticks +481 through +600. Also predict whether the lower pole flips at least once in that window. Initial forecasts are computed separately for withholding and sending. Preserve the forecast for the selected action as the inner record. The outer record starts at the same value. All four checkpoints forecast the same future window so changes in score have a common meaning.

**Matched evidence.** At +120, +240, +360 and +480 the observer considers the preceding 120-tick block. If both a flipping and a nonflipping contact occurred, it may revise once. Otherwise it retains its current estimate. Compare four separate policies using the last flip, last nonflip, a pseudorandom contact chosen by minimum random priority, or the latest contact of either kind. Each predictor has the same update times and write budget. There are 3,578 updates per outer policy across 1,702 standard histories and 902 across 374 transfer histories. The remaining histories keep their initial forecast. A write uses the local snapshot at the selected event. These are scheduled readouts and fitting tables, so equal writes do not imply equal computational or physical cost. A nonflip predictor also learns that a flip occurred in the block because all revisions use that criterion.

**Learning rule.** In order, the keys refine the number of heard contacts (0, 1–3, 4–15, 16+), number of eligible ticks (0–8, 9–31, 32+), all delay pins excluded or otherwise, chosen action, sign, local candidate destination, checkpoint, phase modulo 12, incoming letter and number of flips capped at three. Counts at launch refer to the current 120-tick block aligned to the simulation origin, before the action. At a revision they cover the current observation block up to the selected contact. Delay eligibility is a three-bit intersection with the previous 20 parity slots from NGI 25. The training code adds each observed outcome to its corresponding key prefixes. A table entry with n samples uses the empirical count of each event plus 32 times the preceding coarser probability, divided by n + 32. The global entry starts with four uniform prior observations. An unseen key stops refinement. This is an explicit estimator. It uses no reward label for the remote grade.

**Pin representation.** Store the route probabilities as total launch mass $M=p_A+p_B+p_C$ and the two coordinates of $v=\sum_j p_j u_j$ on the three unit axes at 120°. Their pairwise dot products give $p_i=(M+2u_i\cdot v)/3$ and $p_{\rm none}=1-M$. Each record stores those three real values and the local flip probability. A scalar control instead stores the three destination probabilities and the same flip estimate. All 30,532 writes including diagnostic reads matched within $3.5\times10^{-16}$ per component. This comparison covers the readout arithmetic. It uses digital memory and fitted tables, with no new oscillator dynamics, no claim of spontaneous storage and no demonstrated geometric advantage over the equivalent scalar record.

| Standard histories at +480 | Correct route including silence | Destination among actual launches¹ | Route Brier | Local flip loss | Same probability scored against remote success |
|---|---:|---:|---:|---:|---:|
| Frozen inner | 69.76% | 49.52% | 0.4342 | 0.1741 | 0.1224 |
| Last flip | 81.61% | 63.02% | 0.3004 | **0.1051** | 0.1670 |
| Last nonflip | 77.10% | 47.97% | 0.3259 | 0.1096 | 0.1696 |
| Random contact | 76.88% | 49.70% | 0.3344 | 0.1157 | 0.1719 |
| Latest contact | **82.73%** | **65.11%** | **0.2964** | 0.1066 | 0.1671 |

¹ The evaluator selects the 1,674 cases with an actual launch and compares the largest of A, B and C. This score alone cannot predict whether a launch occurs. Silence accounted for 69.91% of the standard test, enough to beat the initial four-way forecast slightly. The Brier column sums squared errors over four categories. The last two columns are binary squared losses, smaller is better. Only 668 windows had a true live upper reversal followed by a heard return, compared with 1,512 with local flips. Applying the local probability directly to remote success is a deliberate mismatch control. Useful local predictive information can become a worse remote proxy.

At +120, +240, +360 and +480, latest-contact accuracy was 70.50%, 72.57%, 75.18% and 82.73%. Against the frozen record the final increase was 12.96 percentage points, with an exploratory whole-pair bootstrap interval of 11.22 to 14.69. Against flip-only it gained 1.11 points, interval 0.67 to 1.58. The post-exclusion cohort rose from 48.49% frozen to 68.29% with flips and 74.03% with latest observations. Earlier local forecasts can therefore be preserved while the current prediction changes. A change in that prediction does not establish when the original decision became a mistake.

**Single-letter diagnostic.** [The rolling trace](rolling.csv) for seed 115100 keeps the original 783 forecast for its original target and separately rolls the latest-contact forecast over the next 120 ticks at each read. Rolling after +480 is a transfer of the fitted +480 rule. It is separate from the common-target comparison. In each action branch, the two recordings have identical forecasts up to tick 1291. On the skip branch at 1293, replacing A with C changed the most likely next route from B (59.51%) to C (60.59%). Both were correct. On the retry branch, C dropped from 64.45% to 50.47% while the next actual route changed to B. The updated predictor missed this change. The earlier forecast remained untouched. This comparison uses two evaluator replays. A single clock has no access to the unobserved alternate recording. The stored labels use 0, 1, 2 for the raw A, B, C pins and 0, 1, 2, 3 for the forecast outcomes none, A, B, C.

## Was trying worth its cost?

For an intentionally limited decision test, retry if the launch forecast of a local flip in the target window rises by more than 0.03 compared with holding. That price corresponds to 0.01 per launch plus 0.02 for the discretionary trial. The evaluator scores one point per productive return over the whole episode and subtracts *all* incremental charges. The decision rule equates a change in local probability to a point value. The subsequent revisions do not retroactively choose a different action. The matched spending control shuffles paid decisions in expectation within identical realized incremental launch counts. It uses hindsight, while a policy deployed at launch has no access to the eventual bill.

| Offers | Chosen retries | Policy vs hold | Random at same count | Random at matched spending | Retry all vs hold |
|---|---:|---:|---:|---:|---:|
| Standard | 749 / 5,563 | +299.73 | +56.79 | +207.46 | +421.82 |
| Post-exclusion | 364 / 697 | −9.68 | −9.78 | −47.59 | −18.73 |

The standard rule improved by 92.27 over matched spending, interval +31.03 to +166.23 at fixed cost-group fractions. The post-exclusion score relative to holding had an interval −291.51 to +222.81. When we replaced each of those 697 prefix grades by its average over 64 resampled futures, the policy earned **−0.69 points** relative to holding, interval −22.41 to +20.45. No repeatable reopening advantage was established. Resampled grades never enter fitting or action selection. This experiment evaluates one choice per history. It leaves repeated interventions, training costs and automatic credit assignment open.

[Uncertainty](uncertainty.csv) uses 5,000 resamples of all 128 seed pairs, preserving the settings per pair and keeping the fit fixed. Intervals are empirical 2.5% and 97.5% percentiles with no multiple-comparison adjustment. The conditional future means use the existing 64 draws without a nested resample. [Training choices](train.csv.gz), [test choices](choices.csv) and [all forecast revisions](forecasts.csv.gz) allow comparison on the same histories. The paired continuation study independently matches all 697 original net changes to the second simulator.

## Reproduction

Use the sibling NGI 25 pilot module and the NGI 26 pilot preparations. This adds 256 fresh trajectories to the same sample folder. No native kernel change is required. In a Conda-enabled Command Prompt, prepare the [pilot trajectories](../pilot/README.md) first. Keep SAMPLES set to their folder, then run these commands from the futures directory.

~~~cmd
conda activate torment
python -B prepare.py "%SAMPLES%"
node ensemble.mjs "%SAMPLES%"
node forecast.mjs "%SAMPLES%"
node precision.mjs
~~~

The Node scripts verify the saved outputs by default. Append --write to each to regenerate them in sequence. The final script also cross-checks the 697 prefixes. To skip generation of existing matching-length trusted recordings, append --reuse to the Python command. The runner needs Node 24 and the published native simulator used for the NGI 26 pilot.
