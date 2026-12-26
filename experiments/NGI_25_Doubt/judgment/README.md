# NGI 25 · Can doubt help a clock spend one retry well?

**The learner identified better occasions to try. It still tried too rarely at these prices.** In an independently randomized test, taking its advice to retry produced a direct, productive reversal on 4.03% of sends. Sending when the learner recommended skipping produced one on 1.03%. The clock learned from local contacts only. The reversal count came from the grader.

[Executable](judge.mjs) · [Results](summary.csv) · [Paired comparisons](paired.csv) · [Randomized audit](calibration.csv) · [Equal spending](shuffles.csv)

## Did a retry change what came back?

The audit randomly chose send or skip with probability ½ at each eligible quiet decision. The trained rule made a recommendation before the independent choice. Both columns use the observed contact at precisely one round trip later, even if the lower end withheld its launch.

| Recommendation | Heard after send | Heard after skip | Difference | Actual productive sends |
|---|---:|---:|---:|---:|
| Retry | 658 / 5,112 | 440 / 5,031 | +4.13 percentage points | 206 / 5,112 |
| Skip | 1,844 / 69,123 | 1,176 / 69,333 | +0.97 percentage points | 710 / 69,123 |

The rule predicted 754 contacts among the 5,112 recommended sends. It saw 658. A reply could come from an unresponsive tape. Conversely, changing an upper pole can redirect many later launches. The immediate contact target captures only part of the value of a retry. These conditional comparisons refer to randomized histories. The deployed policy generates different histories.

## Which controller earned more?

The grading rule awards one point when a lower launch flips a live upper pole and the resulting flight reaches the lower end. It charges 0.01 per launch and another 0.02 per quiet retry. Each method has 6,144 test histories. The last column adds one equally large training cohort. The learners pay for the actual randomized training launches and receive the effects achieved there. Each simple control runs its own strategy through both cohorts.

| Policy | Test retries | Productive returns | Test net | Training + test net |
|---|---:|---:|---:|---:|
| Recent contact within 24 ticks | 0 | 127,390 | 115,179.29 | 227,911.05 |
| Repeat every 48 ticks | 148,241 | 133,315 | 116,320.41 | 230,332.51 |
| Suspend for 480 ticks after an impossible launch | 143,089 | 133,566 | 116,724.51 | 231,065.93 |
| Suspend indefinitely after that evidence | 128,588 | 133,608 | 117,201.50 | 231,990.25 |
| Learned timing and evidence only | 1,728 | 127,485 | 115,214.86 | 229,994.61 |
| Add strength of expectation | 8,952 | 128,282 | 115,760.35 | 230,540.10 |
| Add NGI 10 surprise count | 8,609 | 128,135 | 115,625.81 | 230,405.56 |

The surprise count changed 1,481 decisions relative to the strength-only lookup on the same states. On each policy's own replay it cost 134.54 points overall. It gained 66.01 on reply-only histories and lost 200.55 on ordinary histories. A positive overall benefit from counting surprises remains unestablished.

The full learner beat recent contact alone by 446.52 points, winning on 49 of 128 paired seeds. Removing its best pair still left +254.77. It lost 694.60 to regular retries, even though it won on 71 pairs. It beats that control on test if the extra retry fee rises above about 0.02497 with the same frozen actions and launch price. Counting the randomized learning period, its advantage over regular retries at the original fee was only 73.05 points. The indefinite suspension rule still led by 1,584.69 points. Computation and digital storage are unpriced.

## How the clock learns

1. Use independent lower and upper preparations from 75100–75227 and 85100–85227 for fitting. Freeze the tables and use 155100–155227 and 165100–165227 for test. The development examples 115157 and 135157 never enter the fit or the test. Each pair supplies 48 conditions across both local parities, delays 18–20, paired and independent calendars, ordinary and immediate reply-only partners, and complementary live/replay schedules. Conditions sharing a seed reuse its native tapes.
2. Keep listening. Send normally if a contact occurred within 24 ticks. Otherwise offer one optional launch at the first eligible tick with at least 48 ticks since the preceding offer. A skip consumes the same opportunity. The longest tested round trip is 40 ticks, so the next offer cannot overlap the pending outcome. During training, 74,736 of 149,891 randomized offers launched. [Assignments](assignments.csv.gz) record propensity, action and subsequent local outcome. The historical protocol uses the same lower eligibility on live and donor runs. Here the delay is known and fixed.
3. At the due tick, set y to 1 for a heard pin and 0 otherwise. Reuse the [NGI 10 controller](../../NGI_10_20261225/decide.mjs) with signed outcome b = 2y − 1. It updates x to (7x + b)/8. An outcome with bx below −0.2 counts as a surprise. Other outcomes clear the count, and four surprises reset it. The score describes expected contact under the local action history. It does not measure a partner's intentions.
4. The [chosen-outcome table](fit.csv) uses phase t mod 12, a bit indicating any contact in the last 480 ticks incompatible with a lower opening at t − 2D, and the NGI 10 strength and surprise cell. The cell has five bins for |x| and three count groups (0, 1, 2 or more). Its key is phase + 12 × evidence + 24 × cell. At the choice point, the evidence looks back from each contact's own tick. Tables separately pool the count or both internal variables. Require 24 observations per action, otherwise back off to the less detailed table. With no supported estimate, skip. The fitted rule sends when the difference of the two smoothed contact rates exceeds 0.03. Each rate uses (heard + 2)/(trials + 4).
5. A separately evaluated NGI 10 quadrant representation stores n in the quadrant and x through cos(2θ) = √3 x / 2. It gave the same cell and action at all 149,127 test decisions on the full policy. This checks the coordinate calculation in ordinary arithmetic. There is no extra oscillator or demonstrated physical retention.
6. The action sees the current and historical lower eligibility and arrivals only. A separate world simulator applies the launches, signs and donor switches. The [pilot implementation](../pilot/decide.mjs) independently replays every full learner action plan and checks its incoming letters, traffic and effects. The held-out randomized audit measures predictive value after freezing. Its outcomes never update the trained tables.

## Same spending, different timing

Keep all ordinary sends and permute the full policy's paid launch bits among its own eligible quiet offers. Each of eight permutations preserves exactly 1,233,701 total launches and 8,609 retries. The original schedule gained 144.125 effects on average. Individual differences ranged from −263 to +524. In one shuffle the control did better. After intervention some originally quiet times can cease to be quiet. This is a retrospective control with known spending, separate from the online competitors. The first permutation appears in the paired table.

## Reproduce

The [frozen adapter](frozen.mjs) loads the fitted counts without training. Call `frozen(D)` once per episode, then invoke the returned function with the tick, eligibility and contact at every local parity tick, even on unavailable openings. It uses a circular history of D lower eligibility flags. At a nominal delay that differs from the true delay, a clue can be mistaken. The action does not permanently exclude a response convention.

The [adapter check](check-adapter.mjs) reconstructs 72 held-out transcripts from repeated pilot replays. It uses the highest-retry example per policy, calendar, delay, parity and response convention. Later choices are blank until their decision windows. Counts of contacts, launches, retries and productive effects match the saved rows. This is a compatibility check on selected examples.

Use a Conda-enabled Command Prompt in this directory. Reuse the parent project's prepared sample folder if available. The first preparation command also refreshes the pilot's generated forecast module from its local source.

```bat
conda activate torment
set "SAMPLES=%TEMP%\ngi25"
python -B ..\pilot\setup25.py "%SAMPLES%" --reuse
python -B ..\fresh.py "%SAMPLES%" --reuse
node judge.mjs "%SAMPLES%"
node check-adapter.mjs "%SAMPLES%"
```

The default verifies all tables after decompression and newline normalization. Add `--write` to replace them. In the [training](training.csv.gz) and [test](test.csv.gz) tables, run IDs link to the corresponding cohort and reply = 1 means reply-only. The summary pools both conventions under reply = 2. Counts unavailable to a baseline are blank in individual rows and aggregate to zero. The assignment field `strong` is the strength bin and `count` is the predecision surprise count.
