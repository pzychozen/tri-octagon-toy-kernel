# How the prediction experiment works

[Main findings](README.md) · [Frozen plan](plan.md) · [Checksums](frozen.json) · [Decision totals](evidence/metrics.csv) · [Per-history records](evidence/histories.csv) · [Paired intervals](evidence/differences.csv) · [Time to recovery](evidence/recovery.csv)

## What the evidence cannot tell us

The controller can learn how well delivered advice predicts outcomes in a specified task. It cannot attribute every miss to a particular cause. Both routes can be late. Correlated delivery faults can make a reliable adviser appear unreliable. A phase representation and its matched scalar implementation produced identical actions. There is no evidence here that a clock is more intelligent or efficient than the scalar implementation.

The 042 equations supply evolving state and an interface for rotations and readings. Learning, thresholds, arithmetic, initial preparation, source addresses and the cost model were explicitly programmed. The criterion for when to question advice is fixed. What changes through experience is a forecast for each adviser. No production weights or policies were trained.

## A consequence without an answer key

The [environment](world.mjs) presents independent forks in a simulated route network. One road is the current route and one is an alternative. Each trial has a fresh default. There is no carryover of traffic from the last route choice. A visit is one opportunity for one named adviser, with both advisers visited in random order each round.

- A hidden binary road is selected uniformly. In 80% of cases only it can deliver on time. In 10% both can and in 10% neither can. On-time journeys take 3–5 units and misses take 7–9, with a six-unit budget. The deadline is separate from the charged observation delay.
- A recommends change or stay, as does B. The advertised reliability is the probability of naming the hidden road. It is equivalent to the probability of good advice on decisive forks. At a tie neither adviser knows the tie outcome. The controller receives one requested source and recommendation at a time. The grader records conflicts between the two potential recommendations on that same fork. It can force them to oppose one another.
- An inspection costs 0.20 and two extra clock updates. It supplies a fresh cue pointing to the hidden road with probability 0.95. The cue is generated independently of the recommendation conditional on the road. On inspection the controller takes that route. It receives no diagnosis of whether inspection was necessary.
- A deadline miss costs one, even if unavoidable. Wrong accepts are changes when staying alone would succeed. Wrong refusals are stays when changing alone would succeed. These are distinct from following or opposing a bad suggestion. Wrong decisions count only avoidable misses. Both successes and failures at ties leave that count unchanged.
- The [controller process](participant.mjs) receives the public address and delivered advice, returns a pre-outcome estimate and whether it wants an inspection. The [parent](trial.mjs) executes the selected road or inspection cue, then returns the chosen action and its one arrival bit. There are ten free updates before incorporating feedback, plus two for an inspection. The clock's forecast for its selection is a deterministic function of the already emitted estimate and chosen action. The IPC implementation calculates this expression when logging the observation. In [the combined experiment](together.mjs) the outer controller computes the forecast before waiting for the observation. Neither controller receives the counterfactual, tie type, reliability, switch time or guard truth.
- The guard runs separately. A route choice is a provisional task action with no authority to trigger a protected memory write. An independently recorded NGI 08 feasibility test followed by confirmation is the sole write policy. No withheld edit is assumed safe. The route experiment pairs eight consecutive opportunities with a recorded eight-event history and cycles through the 1,024 histories. Every condition of 32,768 decisions reuses the 8,192-event guard tape four times. No route outcomes influence that tape.

### Forecast error and learning

Let $s=+1$ for A and $s=-1$ for B. In the main phase arm the two extra mirrored pairs carry angles $a,b$. The score $x_s=\cos(a+sb)$ estimates twice the probability of arriving on time when following that delivered recommendation, minus one. Scores start at zero. Write $u=+1$ for following advice, $u=-1$ for opposing it. Before seeing arrival $Y\in\{0,1\}$ the forecast is $r=(1+u x_s)/2$. Define

$$
e=Y-r,\qquad y=u(2Y-1),\qquad x_s'=\frac{7x_s+y}{8}=x_s+\frac{u e}{4}.
$$

That is the direct link between a prediction error and a change in opinion. The phase implementation takes $d=\operatorname{wrap}(\arccos x_s'-(a+sb))$, adds $d/2$ to $a$ and $sd/2$ to $b$. The other angle combination is invariant. Both rotations act on actual 042 faces with accumulators clamped. This version uses a controller that can read both local scores centrally.

The update needs no knowledge of the unchosen road. On decisive forks, $y$ is positive when the delivered advice named the successful road, irrespective of the chosen action. At ties it is noise with mean zero **because the two kinds of tie are equiprobable and hidden**. This property would need retesting under asymmetric ties, different feedback or selection-dependent traffic. If the adviser is correct on decisive forks at rate $\rho$, following its perfectly delivered advice succeeds with probability $0.1+0.8\rho$ before conditioning on a check. The forecast is deliberately based on the adviser's score and selected road. It is not a calibrated estimate conditional on new inspection information.

The [policy](learner.mjs) questions a source on its next visit if $|e|>0.60$ or its current $|x_s|\le0.32$. Otherwise it follows positive scores and opposes negative ones. Ties favor following when no inspection is available. The uncertainty band corresponds to a 0.34 expected cost of inspection including expected misses. The forecast error cutoff is a design choice. A successful but unlikely arrival can be surprising too.

## Results on the hidden reversal

128 independent simulated histories, each with 128 rounds, each containing both advisers. A and B start with reliability 0.05 or 0.95 balanced across histories. In the primary comparison only A reverses. Its hidden zero-based change index is uniform from 42 through 71. The four starting combinations share the same number of histories. Seeds, routes, delays, votes, cost and check draws are shared across policies on each history.

| Method | Paid | Wrong change | Wrong stay | Wrong / all | Wrong / unchecked | Total cost |
|---|---:|---:|---:|---:|---:|---:|
| Inspect every time | 32,768 | 637 | 683 | 4.03% | None unchecked | 11,303.6 |
| Learn from inspections only | 1,145 | 3,908 | 4,053 | 24.30% | 25.01% | 11,620.0 |
| Freeze estimates after visit 24 | 3,493 | 3,683 | 3,799 | 22.83% | 25.00% | 11,610.6 |
| Update every time, never inspect | 0 | 1,035 | 1,019 | 6.27% | 6.27% | 5,484.0 |
| Inspect on uncertainty only | 3,443 | 809 | 764 | 4.80% | 4.94% | 5,691.6 |
| Uncertainty and surprise, phase | 7,072 | 730 | 714 | 4.41% | 4.58% | 6,288.4 |
| Two scalar estimates | 7,072 | 730 | 714 | 4.41% | 4.58% | 6,288.4 |
| One pooled estimate | 17,710 | 1,078 | 1,133 | 6.75% | 9.90% | 9,183.0 |
| Randomly shuffled addresses | 17,165 | 1,211 | 1,309 | 7.69% | 10.34% | 9,383.0 |
| One random visit per eight | 4,096 | 990 | 989 | 6.04% | 6.29% | 6,228.2 |
| Fourth visit per eight | 4,096 | 997 | 999 | 6.09% | 6.32% | 6,245.2 |
| First alarm or uncertainty per eight | 4,096 | 928 | 933 | 5.68% | 5.88% | 6,110.2 |

The fixed-budget policies allocate one check per adviser in each eight-visit block. If no trigger arrives the targeted policy spends its check at the last visit. The random policy draws one position per block. Neither sees a future outcome. At equal budget the targeted rule reduced errors per opportunity relative to random by 0.36 percentage points, paired 95% interval 0.20–0.52 points. Relative to periodic the reduction was 0.41 points, interval 0.25–0.58. These comparisons use the same numerical averaging rule. They isolate scheduling, without a special advantage for geometric storage.

**The price matters.** Over the main run the phase rule prevented 129 mistakes relative to uncertainty alone by buying 3,629 more inspections. Holding these two policies fixed, the break-even price is about 0.0355. The experiment charges 0.20. Simply learning continuously without checks was cheaper than either policy and allowed 2,054 avoidable errors. The best observed cost and fewest mistakes belong to different choices.

| A visits relative to the hidden change | Opportunities | Phase errors | Phase checks | Uncertainty-only errors |
|---|---:|---:|---:|---:|
| Previous 16 | 2,048 | 100 | 318 | 97 |
| First 16 | 2,048 | 193 | 1,231 | 336 |
| Next 32 | 4,096 | 150 | 663 | 154 |

In the first 16, the phase policy cut error per opportunity by 6.98 percentage points, paired interval 5.81–8.11. Its unchecked error rate was 159/817 or 19.46%. In the next 32 it was 134/3,433 or 3.90%. The phase policy saved 0.0473 cost units per opportunity early and spent 0.0208 extra later. In the world with no change it spent 0.1824 per trial against 0.1599 for uncertainty only, preventing just five errors. The paired no-change difference in error rate includes zero.

Recovery means the fourth consecutive pre-choice score with the newly correct sign in the first 48 visits. All 128 phase runs met it. Median 10, mean 10.54, paired-history bootstrap interval for the mean 10.16–10.94. Uncertainty alone averaged 10.29. An alarm reduced early decision mistakes without accelerating score recovery. Freezing at 24 visits led to only 1/128 qualifying runs. The inspect-only feedback control had 0/128. Non-recoveries count as horizon plus one. The change-back task has two 32-visit horizons. Both recovered in all 128 histories with a median of 10 at each reversal. Crossings can occur by chance. This statistic is neither permanent memory nor an internal claim to have detected a change.

At the untouched address the phase policy gave identical actions, inspection decisions and scores within tolerance over all 16,384 paired opportunities. After the change, A's route or inspection decision differed from its stationary twin on 2,509 of 9,228 opportunities. With a pooled estimate, 7,560 decisions at the unaffected address changed. [Matched histories](evidence/untouched.csv) · [Time course](evidence/relative.csv) · [Recovery intervals](evidence/recoveryDifferences.csv)

The grader resamples whole histories with replacement 4,000 times. Each paired contrast uses the per-history difference before resampling. Reported intervals are percentile summaries for this synthetic bank. They are descriptive, with no correction for multiple exploratory comparisons. The event count includes repeated policies, traffic and controls.

### Delivery, utility and inspection are different observations

The main advice channel is perfect. In the transport control, independently flip A's instruction with probability 0.30 after the hidden boundary, leaving its competence unchanged. The receiver returns the observed bit. A mismatch causes one clean repeat and echo. This symbolic link uses two slots per instruction and two for a retry. Those slots are logged separately from 042 evolution and the old guard. For 2,690 detected errors the retry restored the same advice and aggregate results as the constant world. With paired flips on the reverse link, 2,690 wrong recommendations were silently accepted by the channel. Errors rose from 1,317 to 2,210. The task cannot identify the source of that decline. A reversal plus detectable delivery errors produced the same task results as the clean reversal after retries.

The [older guard](guard/README.md) had 2,935 valid writes on 8,192 clean requests and 2,210 on the matched impaired tape. No wrong writes or protected losses occurred. The faulty tape included 1,607 substitutions, 606 unreadable messages and 533 failed confirmations. A safe plan still needs confirmation. The two tapes exercise unrelated packet traffic and are read-only overlays. They are not evidence that a navigation output would be safe to write to the older memory.

Raw logs are compressed CSV files under [evidence](evidence). Each row contains the source, sent bit, first received bit, echo, retry and delivered bit. The guard columns include sent and heard interval words, local plan feasibility, echo request, actual write, validity, losses, steps and index. The task columns include separate grader-only change and stay outcomes, forecast, alarm, inspection, action, delayed arrival, signed error and post-update score. A blank plan means unreadable. The guard confirmation with its returned word and grant can be looked up in [tape.json](guard/tape.json) by planIndex and the within-eight guard round. The guard round is the zero-based event index within a history modulo eight. The two sources occur in the order recorded for that round. No counterfactual action modifies the learner.

## State and time costs

- The primary two-score learner uses four auxiliary 042 triads, 44 numerical fields. Two temporal alarms, one bit per public address, affect the next decisions. The two score values are calculated from phases and are not saved as a second live estimate. The matched numeric controller stores two scores and the same two alarm bits. The pooled policy addresses a single active score and one alarm. All 042 accumulators remain at zero.
- The general test harness allocates two visit counters, two block-use flags, two random positions and two deterministic random streams per policy for the comparison arms. Only the matched budgets need the visit positions and block scheduling state. The shuffled control uses a random address on each visit. There is one outstanding decision record with the address and indices, proposal, inspected flag, forecast value and two pre-update diagnostics. It is discarded after the outcome. Counters, policies and transient arithmetic are software. The controller never receives an outcome for the unchosen route. The simulator and the external grader retain their own schedules, evaluation copies and logs.
- During a main phase history each triad gets 128 settling steps, 10 updates per opportunity, another two for each check and a final 4,096-update hold. Across 128 histories in the reversal arm that is 341,824 task updates plus 540,672 for settling and holds. Multiply by four for elementary triad steps. Arithmetic and clocks used by the external grader are not charged as 042 updates.
- In the separate radio trial, two inner pairs store the scores separately. A third pair serves as the outer detector. Forecasts use 511 signed levels mapped to integer $j=\operatorname{round}(255(1+x))$ and cost 150 updates. The outer controller uses the detected value $j/255-1$. It observes the chosen outcome, latches its alarm and returns the sign $y$ in 25 updates. The inner side updates its own score. The gate uses the NGI 08 registered spring and explicitly programmed scales. Its temporary counts, scale settings, six digits and velocity residuals are priced in communication time. The return feedback slot presumes correct timing. This experiment transmits feedback using a bidirectional channel. It does not use the new six-duration order decoder.
- In 32 histories, the relay made 1,799 inspections, 366 avoidable mistakes and 1,223 misses in 1,519,118 clock updates excluding setup and final holds. The rounded numerical baseline matched every decision. Blocking the return left both estimates neutral. It forced all 8,192 inspections, allowing 355 mistakes and 1,212 misses. The cost rose from 1,582.8 to 2,850.4 even though mistakes fell. No blocked run recovered a score sign. Silence receives no implicit positive interpretation.
- The separate [storage study](storage/README.md) distinguishes 48 original fields from 70 with two new triads and 92 with four new triads, including the four map entries. The [joint replay](together.mjs) keeps the four older faces and two new ones. Both new faces are inner because that clock must predict both sources locally. Each gets a relative phase against the same old second face. The outer processor holds the two alarm bits. The two scalar references in the test harness are grader-only. It samples 32 evenly spaced indices among the 414 fresh histories with successful first edits. For each it settles the old memory, confirms a protected first edit and establishes the two new scores. It runs 256 route decisions, checks after each update and again after common turns and a 4,096-update hold, then confirms an undo. The 8,192 visit holds add 33,554,432 updates. Initial and final map exchanges cost 325 updates each, with an additional 4,096-update hold per exchange. Enrollment and two extra face preparations are separate.
- The joint controller sees one chosen outcome per visit. The inner side receives the bit encoding whether that outcome supported the advice. The output of the observer contains the signed error, not the alternative result. The grader supplied the current recommendation bit and the address. There is no autonomous source discovery or demonstration that the added faces are existing physical parts of the cube.

## Reproduce locally

Run from this folder under Windows Command Prompt with Node 24.24.0. Earlier NGI 05–08 folders and the sibling toy checkout are dependencies. The research pack and native kernel remain read-only.

~~~cmd
conda activate torment
node pilot09.mjs ..\.. ..\NGI_08_20261225\Return_trip.html
node run.mjs
node events.mjs
node together.mjs
node view.mjs
node repeat.mjs
~~~

[The run driver](run.mjs) checks [frozen digests](frozen.json) before running the fresh worlds. To exercise the small development bank use the environment setting NINE_DEV=yes, then clear it before the full run. [events.mjs](events.mjs) also runs [statistics.mjs](statistics.mjs). In a first draft of the event reader some CSV column indices were one position early. The consistency assertion caught this. The reader now verifies the choice, outcome, action forecast, updates and error fields before computing the trajectory comparisons. No original events or policy decisions were changed. The time study separately documents its corrected preparation-key error.

The main refresh in [repeat.mjs](repeat.mjs) compares 11 compressed event logs and 11 history files plus the three primary summaries in a temporary directory. SHA-256 of the filename and digest list was edfa76796c8e5719258dc62e0ad397083532bb4cf830c772c458f65d877e668a. It also replays both supplied pilots. Re-run the combined check with NINE_MATCH=yes to compare against together.json. The timing, guard and storage notes give their own independent verification commands. The displayed history uses the four-triad phase study. The auxiliary radio and shared-reference replays are reported separately.
