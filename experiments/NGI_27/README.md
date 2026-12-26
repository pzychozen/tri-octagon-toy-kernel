# NGI 27 · What can a clock learn by waiting?

[Initial replay](REPLAY.md) · [Witness](witness.csv) · [Deliberate silence](probe.csv) · [Spring tests](wire.csv) · [First test](test.csv) · [Independent repeat](repeat.csv) · [Next study](../NGI_28/README.md)

**The original spring cannot distinguish two identical gate and proximity histories.** A timed signal from the outer clock can report whether it actually responded. A second intervention can sometimes expose playback without a report. In the constructed example both carry the same information. They have very different costs.

This is a standalone controller experiment using NGI 27 recordings, the NGI 07 implementation of the Research 042 spring and Research 047 opportunities. It leaves the native equations alone. A point in this experiment requires a live reversal and a heard return. Counting only delivered letters would change the problem.

## The experiment at three instants

On lower seed 275193, partner 285193, salt 13, delay 19, the eligible extra B at 347 is optional. The ordinary controller still launches at 479 even after declining the earlier attempt. The [independent observer](witness.py) reconstructs every action, fee, pole update and credited live turn and compares the unmodified branches with the simulator. Let $k$ be the first playback tick.

| First playback | Hold points | Retry points | Retry advantage after fee | Hold and omit 479 | Letter at 517 after omission |
|---:|---:|---:|---:|---:|---|
| 369 | 171 | 173 | +1.97 | 171 | C |
| 498 | 174 | 174 | −0.03 | 174 | C |
| 499 | 175 | 174 | −1.03 | 172 | A |

With the ordinary launch at 479, all three schedules deliver C at 517. For 498 and 499 the entire lower observations and upper signs and letters match under each original action. The live hold at 498 in schedule 499 earns the additional point. Playback copies that response in schedule 498. A spring driven only by matched observables cannot separate the two.

If we suppress the send at 479, the live upper end stays positive and returns A where the recording still returns C. Silencing the transmitter from 347 onward also yields C, C and A. No live reversal occurred in that silenced slot. The difference reveals how the stipulated partners behave when an input is missing. Unrestricted playback could mimic the omission itself. See the [512-pair test](../NGI_28/transfer/README.md).

## What the spring conveys

[wire.mjs](wire.mjs) uses the original spring-only link with both accumulators disabled. At 519 and 521 the upper end has an opening, with a guard tick between them. For an extra examination, a trusted observer of the upper operation selects the first slot for zero or the second for one. The bit is whether a live turn occurred at 498. For these schedules this equals live credit, which the test checks retrospectively. Ordinarily a turn alone does not guarantee credit. This is a new writer with an agreed frame and a truthful event flag. The learner never receives the live/playback switch.

The receiver thresholds its own residual

$$
v' - 0.8v - 0.05z' + 0.30(h-h_0) = -0.10(h-h_0)g .
$$

Here $g$ is sender proximity on a commanded opening and zero otherwise. A middle pulse, both pulses or neither is unreadable. Each attempted frame costs 0.02 points by convention, including failed attempts. The threshold 0.0003718742 is inherited from NGI 21. The [response bank](responses.csv) tests both inputs on each of 512 separately initialized pairs, then independently samples a pair per examination. This measures a reset link, not a long unbroken communication process.

* All 1,024 clean symbols decoded. A fixed schedule independent of the event produced identical measurements under both bit values. Blocking the link or offsetting the gates 15° erased all symbols.
* Independent Gaussian noise of standard deviation 0.0001 on each of the three measured h and v inputs caused 20 erasures and no wrong symbols. At 0.0003 there were 572 erasures and 27 wrong symbols. Local z was exact.
* Inverting the writer gave 1,024 confidently wrong readings. A readable signal does not validate its author.

## How we paid for information

Population P chooses 369 with probability ¼ and 498 otherwise. Q substitutes 499 for 498. The values of retry are +0.47 and −0.28. A posterior probability $w$ of Q favors retry when $w<47/75$. With an identical action distribution in both worlds, worst-case expected regret is at least $329/1875$ per decision. These are conditional calculations. See [Lean](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/main/lean/TriOctagon/HoldSignal.lean).

Each stream consists of 424 independent episodes conditional on the hidden population. Consecutive blocks last 24–80 episodes inclusive with a fresh fair population draw. A repeat draw need not change anything. The learner receives no boundary, population, preparation ID or alternative future. The visible memory is the last two readable examination bits, initially 00. On an independent ⅛ of rounds it must hold for the examination. Signals from that round can affect only later decisions. Other rounds in training use an independent fair action and only the realized net score. The [four estimated differences](training.csv) select retry for 00 and hold otherwise. The two-bit memory, schedules and price are designed. The action table is fitted.

The test and repeat each contain 512 new streams of this **same three-schedule mixture**. They are not 512 new physical pairs. Values are points per 1,000 offers above always holding, including real intervention costs.

| Policy | Test | Repeat |
|---|---:|---:|
| Always retry | 92.59 | 87.66 |
| Spring report | **158.50** | **153.82** |
| Same prepared bits shuffled across active streams | 30.87 | 27.77 |
| Invert the writer | −51.98 | −53.95 |
| Omit 479 in each examination | 21.70 | 12.50 |

The spring beat retry by 65.90 and 66.16 per 1,000, with paired standard errors 3.33 and 3.45 across streams. The shuffled arm preserves frame times and counts and the cross-stream distribution of bits each round. It couples streams and its per-stream standard error is descriptive. Local C or the first-turn flag alone led to identical decisions. The clean wire recovered exactly the decisions of the free event ledger and a control thresholding the realized hold score. The learner's intended choice first agreed with the new optimum before the next change in 1,873 of 1,959 switches in test. The median delay among those cases was nine episodes, including already-correct intentions.

On test the 27,098 holds for examination cost 5,014.13 points in foregone retries where the learned intention was retry. The wire cost 541.96. Omitting 479 gave the same decisions, yet cost another 30,239.02 net points relative to ordinary holds. The counterfactual grade is used for this accounting only. [Stream records](test_paired.csv) and [repeat records](repeat_paired.csv) give paired per-offer differences against retry. [Example](example.csv) shows the first stream.

**The benefit disappeared when changes were frequent.** On a separate [rate sweep](frequency.csv), the spring gained 66.00 per 1,000 against retry in the regular family and 93.19 in 160–240 episode blocks. It lost 34.36 in 3–10 episode blocks and 64.13 with independent populations every episode. These are new simulations using the frozen table. No rate optimization was applied to the reported comparison.

## Let returning seeds schedule examinations

[Counts](seed_counts.csv) · [Return calendar](return_slots.csv) · [Results](return_policy.csv) · [Seed study](https://github.com/pzychozen/navier-stokes-three-pins/blob/92d29b6/analysis/seeds.md)

All 7,026 actual emissions from runs 24–36 receive three simulated transits with two 120° steps each, 12 ticks of flight and aligned contact gates. We bin center returns in 424 consecutive 12-tick windows. A window with at least one arrival permits an examination in the corresponding episode. The controller still draws the independent ⅛ coin. The 12-tick sequence supplies a calendar at the episode scale. It is not physically simultaneous with the 5,000-tick simulation. No reward or population label is carried by a seed.

Preparation 24 contributes 1,227 separate launches from 825 ticks. Channel routing made 419 windows available. Combined, chiral and macro Z left 212, 220 and 144 respectively after removing unresolved directions. Gains against retry per 1,000 were 66.40, 16.72, 18.28 and −0.06. Randomly repositioning the same 220 chiral windows gave 52.93. A separate 12-window permission after each actual chiral return gave 20.10. A single shuffled calendar is a timing check. We have no evidence for a special learning property of seed 24. Runs 34 and 35 supplied zero launches.

## Reproduce

Use Python with NumPy and Node 24. From this directory in a Conda-enabled Command Prompt run the following. The wire and learner read the checked-in inputs. No downloads are required.

~~~cmd
conda activate torment
python -B replay_check.py
python -B witness.py
node wire.mjs
python -B learn.py
~~~

Add --write to the individual scripts to regenerate their tables. To recheck the optional seed calendar, place the [survey repository](https://github.com/pzychozen/navier-stokes-three-pins/tree/92d29b6) next to the toy repository and run node wire.mjs --seeds. The independent pilot replay instructions are in [REPLAY](REPLAY.md).
