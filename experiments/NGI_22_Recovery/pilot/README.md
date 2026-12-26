# NGI 22 · Recovering a missed encounter

The [reviewed pilot](repair.mjs) reproduced the supplied results using the two NGI 21 cohorts of 128 preparations each. The import path was adjusted for this directory. The model is 047 Exchange with 30° start, 15-tick flight, 82° reach and local reversals. Neither end's initial sign is provided. Each recorded contact reports the bearing and a transition reading. The observer knows the fault class. The simulator and grader retain the full records.

## Seed 15100

[Trace](seed15100.json) · [Independent set implementation](trace.mjs)

The usable contact at 894 fixes the nearest pin C. The return at 909 arrives on B. C minus B gives +1 for the lower pole just after tick 894. At 898 the nearest pin A and the incoming pin C at 913 imply a post-update sign of +1 at 898. The observed reversal at 898 puts the preceding sign at −1. The only intervening lower opportunity is 896.

An independent set implementation updates a 31-tick window using surviving observations only. Its record of tick 896 retains both outcomes until tick 913. At 913 it requires a reversal but still allows departures A, B and C. At 926 it permits B and C. These are locally consistent candidates, with no guarantee that a complete history realizes each. The separate grader confirms C and a rejection. The transition alone does not supply that verdict.

## Coverage

Random whole-event loss left 165,335 visible returns. The two-contact baseline assigned 71,665 exits. The short rule that waits for just one later linked pair assigned 91,463. The full observer produced the following results.

| Extra ticks after return | Correct | Wrong | Declined | Heuristic errors at matched coverage |
|---:|---:|---:|---:|---:|
| 0 | 78,966 | 0 | 86,369 | 1,147 |
| 2 | 105,743 | 0 | 59,592 | 7,959 |
| 4 | 111,905 | 0 | 53,430 | 10,331 |
| 8 | 115,102 | 0 | 50,233 | 11,689 |
| 15 | 115,782 | 0 | 49,553 | 11,968 |

The heuristic ranks by age of the most recent linked sign, using retrospective answer counts per seed. The value sameDecisions in [coverage.csv](coverage.csv) counts overlap of answered cases only, irrespective of agreement. Reversal diagnostics allow up to 30 ticks **after the affected event**. They found 12,279 of 37,603 erased reversals, including 7,953 first established 17 ticks later. Hiding every upper contact left 128,069 lower returns, no assigned departures and no recovered upper reversals for this observer. Retaining upper contacts with only the transition readings blanked let it assign 195,811 of 220,844 exits.

The [summary](results.csv) contains both cohorts and the combined totals (seed 0). The [per-preparation results](per-seed.csv) contain twelve conditions per seed. The conditions vary the loss pattern and distinguish erasure, blank transition and false positive on a real contact. All twelve had zero mistaken singletons and zero wrong repairs in this replay. Both synthetic ambiguity tests passed. These are correlated replay measurements with exact registration, no travel jitter and no mixed faults.

## Replay

Use a Conda-enabled Command Prompt here. Set SAMPLES to the folder containing the NGI 21 recordings for 15100–15227 and 25100–25227. With a fresh scratch folder, generate the recordings first using the preparation command below. Running repair.mjs rewrites the three CSV files.

~~~cmd
conda activate torment
python -B ../../NGI_21_Spring/prepare.py "%SAMPLES%" --all
node repair.mjs "%SAMPLES%"
node verify.mjs
node trace.mjs "%SAMPLES%"
~~~

[Verification](verify.mjs) checks all 3,072 rows, 36 aggregates and 1,280 matched-coverage counts. Append --write to the trace command to refresh the example. The native equations and recorded trajectories are unchanged.
