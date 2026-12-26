# NGI 24 · Did my choice change the return?

[Open the local replay](Influence.html) · [Pin mathematics and pilot](pilot/README.md) · [Matched decisions](agency/README.md) · [Persistent learning](persistence/README.md)

**The clock can test its own influence by sometimes withholding a launch.** In live and replayed conditions the inner clock saw exactly the same arrivals at the same times. Only the live partner could respond to its new choices. With 25% of outer openings secretly suppressed and 15 ticks of flight, the test flagged influence in **54 of 256 live histories and one of 256 disconnected replays**. A missing echo alone had several possible causes.

The pin clocks also learned a choice between holding and a short change of rhythm. The certificate changed both choices usefully in one tightly matched example. That distinction was rare. A simpler timing rule won important comparisons.

This is a local extension of the 047 Exchange simulator. I assign the inner observer to the lower end and the outer partner to the upper end for the skip experiment. Upper and lower are endpoint roles in the existing simulator. A new spatial identification with the nested shells is not implied. The controllers, launch suppression and observation tests are explicit additions. The native kernel, Lab and earlier studies are unchanged. The [NGI 22 Lean run](https://github.com/pzychozen/tri-octagon-toy-kernel/actions/runs/51922706697) passed. Its verification does not cover these new numerical studies.

## Try the four views

1. **Skipped opening.** Predict why the expected return was missing. Reveal the outer gate on each of the first three examples. Look at trial 4 to see a launch that changes the pin of a return that arrives either way.
2. **Influence.** Scrub through the live and replayed histories. Include seed 55195, the false alarm. Compare the decision at ticks 1,000 and 2,500 and adjust the price of sending.
3. **Pin clocks.** Step between ticks 363 and 365 of seed 35103, then reveal the remote grading record. No packet inspection enters this deduction.
4. **Learning.** Hide the reversal confirmation in the matched example, then change the rhythm after 4,096 idle ticks.

## The outer skip and the inner test answer different questions

A deliberate outer skip can show whether the outer gate mattered to an expected inner observation. To learn whether the inner clock itself had influence, the inner clock needs variation in its own action. I therefore tested both interventions.

At a valid inner opening s, the inner side receives normally and computes target k. An independent fair simulated choice sends the normal flight or suppresses only its outgoing launch. At every scheduled outer tick the outer side independently runs normally or closes its gate for both reception and transmission. The first possible effect of this inner decision at the inner end occurs at e = s + 2D. We wait until after e to assign another inner trial. Other launches continue normally.

The oscillators use different native seeds. We choose fixed gate parities compatible with each one-way delay D and test both local parities. There is a shared tick grid, reliable local history and known, fixed D within a run. The forecast learns from 34,036 actual randomized probes with D = 15, 16 and 17, seeds 15100–15227 paired with 25100–25227 and no added outer skips. Test pairs 55100–55227 and 65100–65227 use D = 15, 18, 19 and 20. Test repeats reuse trajectories. Coupled and replayed histories are paired controls. Their counts are descriptive.

### What if the outer gate had opened?

For each action, a smoothed frequency table predicts silence, A, B or C. It uses only the proposed pin, local pin, current arrival, opening phase, reach and delay parity at launch. The displayed forecast is conditional on the chosen action. The two action predictions can be computed before choosing. The grader replays just the intervening outer encounter with an open gate. Earlier events are identical. The observer never receives this alternative outcome.

At D = 15 with hidden skips, 2,484 of 12,121 probes had a forecast of at least 75% contact. Of the 680 that were silent, the outer gate had skipped 606 times.

| Grade of the unexpected silence | Cases |
|---|---:|
| Opening that gate restores the missing return | 577 |
| A skip occurred, but the return would still be silent | 29 |
| No deliberate skip occurred | 74 |

Thus 577 / 680 were caused by the skipped gate under the model. This is a retrospective grade. The inner clock cannot correctly blame the gate in every individual case. Across all 964 returns lost to the gate in this condition the high-expectation rule flagged 577.

### Did sending make a difference?

At a live upper opening, if the upper launch pin equals the target, the inner launch flips the upper pole before the upper winding is chosen. The opposite action can change the incoming pin without changing whether there is contact. The grader held the prior history and the actual gate choice fixed and switched the inner action. At D = 15 and 25% skipping, **1,311 of the 1,484 changed observations remained contacts in both alternatives**. This explains why a contact counter can miss influence.

The control feeds the inner clock the same upper outgoing tape as the live run. The new inner choices use a separate random stream and cannot affect that tape. All incoming local outcomes, observation times and predictor inputs match exactly, checked per probe. This is a deliberately disconnected partner. It is stronger than shuffling the arrivals, which could destroy their structure.

The early estimate uses launch information alone. The late estimate uses the proposed target, the previous return opportunity's received letter, its corresponding old destination, the local pin and reach two ticks before e, and the phase of e. The previous opportunity precedes this launch's earliest possible return. The two predictors have different features. The late reader still makes its prediction before observing the outcome. The binary control pools that same late forecast into contact or silence. A separate elementary signed-area comparator in the code is a weaker control.

For a local outcome y let p₁(y), p₀(y) be the two frozen predicted probabilities and a be +1 for send or −1 for withhold. Starting at 1, multiply the evidence by

    1 + 0.8 a (p₁(y) − p₀(y)) / (p₁(y) + p₀(y)).

Under a sharp no-influence hypothesis with fresh fair assignments and current-action-independent observations, averaging the two possible factors gives one. For one prespecified reader and run these nonnegative products have probability at most 1/20 of ever reaching 20 under those premises. The simulator uses deterministic pseudorandom draws. This bound is neither a measured guarantee for them nor a joint guarantee over many tests. An alert concerns a history. It is not a certificate for an individual event. No alert means undecided. The bit fields are log₂ evidence, not channel capacity.

| Outer skips 25% | Runs | Live histories with any changed observation | Late alerts, live | Late alerts, replay | Early alerts, live | Binary alerts, live |
|---|---:|---:|---:|---:|---:|---:|
| D = 15 | 256 | 79 | 54 | 1 | 1 | 2 |
| D = 18–20 | 768 | 315 | 156 | 8 | 0 | 1 |

Every late live alert in these rows occurred in a run with an actual change. The hidden change count is a grader statistic. It is unavailable to the rule. The no-skip D = 15 control yielded 64 live and three replay alerts. The stronger 100× threshold with skips gave 45 and one. We should preserve the false alarm example alongside the successes.

[Source](probe.mjs) · [Experiment summary](probe.csv) · [Per-run scores](probe-seeds.csv) · [Skip examples](examples.json) · [Selected paired traces](paths.json)

## Is the evidence worth using?

At the decision tick the clock chooses whether to keep transmitting or just receive. This is a new decision rule on top of trained probabilities. It does not learn a launch price. Every rule below has the same randomized first phase. Probe assignments stop before the cutoff so their outcomes are available. The second phase uses normal launches if chosen. Declining cannot cause new upper reversals. Replayed traffic cannot respond to any launch. The reward is one genuine intermediate reversal followed by a return, with the originating launch in the second phase. Every sent launch counts toward cost, including launches too late to complete. The mix is half live and half replay, with 25% outer skips.

| D = 18–20, 768 live + 768 replay histories | Launches after 2,500 | Effects | Launches after 1,000 | Effects |
|---|---:|---:|---:|---:|
| Always transmit | 35,082 | 1,048 | 588,462 | 48,178 |
| Prior short pin certificate | 16,766 | 1,048 | 265,660 | 45,397 |
| Prior influence alert | 7,569 | 1,014 | 6,683 | 2,148 |

At tick 2,500 the alert rule retained 96.76% of the later effects with 21.58% of the launches of always sending. Compared with the certificate rule, 34 effects were sacrificed to save 9,197 launches. It wins this particular suffix comparison above a price of 34/9197 ≈ 0.00370 per launch. Swapping the alert decisions across paired histories cut effects from 1,014 to 19 at the same launch budget.

**Timing changes the conclusion.** Deciding at 1,000 gave very few alerts and discarded most productive opportunities. The two cutoffs leave different amounts of activity and change the earlier probing regime. They are separate experiments. At 2,500 much of the productive activity has already passed. Pricing the entire episode, the later probe policy used 916,896 launches for 61,308 effects. Normal sending without any probes achieved 62,790 effects with 972,348 launches. At 0.01 per launch the latter wins, even though the influence rule wins the suffix at that price. These outcomes cover a specific mixture of live and disconnected partners. No inference of an inherent geometric learning advantage follows.

[Future choice](invest.csv) · [Decisions per history](invest-seeds.csv) · [Including exploration costs](budget.csv)

## Parallel learning results

**Agency.** The original fitted policy rewarded for locally confirmed reversals made exactly the same decisions after removing its certificate flag. The simple silence policy won the pilot score. Our separate [pulse experiment](agency/README.md) let the lower clock change timing for only 12 ticks before restoring it. In the example with lower seed 55205, three early and eight scored contacts occurred under each of two upper seeds. Against 65126 the learner pulsed and earned 12 true subsequent reversals instead of zero. Against 65138 it held and earned 12 instead of eight. This occurred in a deliberately selected example. Only two of 586 strictly matched follow-up pairs acquired different actions from the flag. Simply holding won the aggregate comparison on those pairs. The follow-up reused seeds.

**Persistence.** Four remembered choices with validity flags survived 4,096 disconnected controller updates in [the retention experiment](persistence/README.md). On an unchanged rhythm in cohort 55100, keeping verified-return preferences raised subsequent effects from 18,878 to 19,771. Under reversal they dropped to 13,816. On a contact-based memory, reconsidering after two misses improved 11,414 to 21,114 under reversal. Contact is informative about the gate parity. It often beat the more elaborate signal. This is external digital storage. The native oscillator did not evolve during that idle interval.

**Self-evaluation.** A routing certificate is conditional on the remote clock following the Exchange law. A prerecorded partner can appear to satisfy that check. The controlled probe tests a different claim about responsiveness. Even a valid influence signal may arrive too late to justify withholding future attempts.

## Follow-up question

Can the receiver use a cheap contact rule while evidence is weak, then buy a small randomized probe only when it could change the next decision? Charge the entire episode, use unannounced switches between live and replayed partners, vary delay and include a genuinely independent gate calendar. Compare a learned policy with an equal-budget random policy, a conventional numerical predictor, a simple silence rule and a rule that never stops listening. The key failure to avoid is treating insufficient evidence as a reason to permanently stop gathering it.

## Reproduction

From this directory use Command Prompt, the project environment and Node 24.24. This checkout includes the NGI 22 and 23 dependencies.

~~~cmd
conda activate torment
set "SAMPLES=%TEMP%\ngi24-%RANDOM%-%RANDOM%"
python -B pilot\prepare24.py "%SAMPLES%"
cd pilot
node listen.mjs "%SAMPLES%"
node audit.mjs "%SAMPLES%"
cd ..
node probe.mjs "%SAMPLES%"
node agency\agency.mjs "%SAMPLES%" step
node agency\agency.mjs "%SAMPLES%" pulse
node agency\agency.mjs "%SAMPLES%" pulse --extra
node persistence\learn.mjs "%SAMPLES%"
node build.mjs
~~~

The pilot writes its four CSVs in the current directory. Other numeric checks use stored tables unless --write is supplied. A standalone replay using the same prepared inputs regenerated all 26 CSVs and three JSON files byte for byte. The final command checks the saved offline replay.
