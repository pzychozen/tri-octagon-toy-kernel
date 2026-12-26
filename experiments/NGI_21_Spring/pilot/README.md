# NGI 21 · Independent replay and pole errors

**A delayed reading can still work if the inner observer keeps the bearing for one tick.** Applying the previous transition to the current contact caused errors. Aligning the readings restored every eligible pin in the fixed-delay control. A later confirmation reduced some wrong corrections but carried no general guarantee.

## What the pilot reproduced

We replayed the reviewed NGI 21 handoff on read-only 047 Exchange frames, starting at 30°, with the standard local flips, 82° reach and a 15-tick trip. The JavaScript and separate Python search agreed on the timing and four-round outcomes for 768 preparation and loss combinations. See [verified log](verified.txt) and [uncapped and capped summaries](pilot.csv).

| Seeds | Arrivals | Two candidates | Wrong nearest | Correct using the change | Rejected flips |
|---|---:|---:|---:|---:|---:|
| 15100–15227 | 119,892 | 78,472 | 38,630 | 119,892 | 71,527 |
| 25100–25227 | 100,952 | 66,405 | 32,659 | 100,952 | 60,359 |

On contact, the active pole changes exactly when the nearest letter equals the arrival. With two options the other letter follows by elimination if the pole holds. The simulator has already made this equality comparison. Treating its transition as locally observable supplies one bit. A destination letter alone leaves two possible origins unless the sign of the earlier departure or an equivalent constraint is available.

For seed 24 the two lower bearings are 46.642604422° at 2204 and 46.642603048° at 2258. Both finish positive, both rejections. The first holds and gives C. The second reverses and gives A. Both are nearest to A.

The pilot transmits the last 15 observed letters indexed by local slot, with blanks allowed. The outer reader checks the observations against its predictions. It requires a common 15-slot slice from the previous 29 due forecasts, allowing 0–14 ticks of forward latency. A blank places no constraint. Each report uses 30 bits and a four-bit reply. A clock receiving reply 15 must wait. Reports end at ticks 29, 59, 89, 119 and so on. Replies have another independent 0–14 ticks of latency. This branch assumes the pilot's separate reliable reporting channel. It does not establish transmission via a spring.

| Additional erased contacts | Original correct / 128 | Additional correct / 128 | Additional wait | Additional total bits |
|---|---:|---:|---:|---:|
| 0% | 128 | 123 | 5 | 6,494 |
| 25% | 123 | 119 | 9 | 8,296 |
| 50% | 108 | 109 | 19 | 10,302 |

These are four-report caps. No wrong singleton occurred in these clean-sensor arms. Erasures only remove observations. Given correct pin labels, exact flight delay, aligned rates and the stated delivery bounds, the true offset always survives.

## Independent stress test

[stress.mjs](stress.mjs) reconstructs each transition only on the current end. The decoder receives the contact pulse, local bearing and measured change. It uses the Lab's nearest-letter tie convention. The outer bank uses outgoing destinations. Scoring separately checks the true arrival and clock offset. The modified sensors never change launches, meetings or pole updates. Each condition reuses a fixed preparation and paired random draws. Treat the 128 independent seed settings per cohort as the comparison units.

* Missing transition readings suppress ambiguous contacts. They leave single-candidate bearings readable. Random inversion acts on the measured transition bit. Both use one deterministic stream per seed, separate from the pilot's additional contact losses.
* A stale reading uses the previous tick's transition at the same end. The other end was active there, if either was active. At this registration the stale reading always says hold. On the additional cohort this caused 33,746 wrong labels. Holding the contact, end and bearing until its delayed transition arrives and sending one tick later restored all 100,952 labels. This assumes known unit latency and no reordering. The outer reader keeps one extra tick and shifts its forecast window by one.
* A report intersecting to no valid offset is a contradiction. The strict rules then keep replying wait until the cap. Unresolved includes contradictions. Each stop or wait counts a four-bit reply. The table charges message bits, with no charge for sensing, computation or framing. Median tick is the reply arrival among correct runs only.

| Additional cohort, four reports | Correct | Wrong | Wait | Bits | Median tick |
|---|---:|---:|---:|---:|---:|
| Clean | 123 | 0 | 5 | 6,494 | 44 |
| Omit all two-candidate contacts | 53 | 0 | 75 | 14,008 | 69 |
| Nearest only | 37 | 2 | 89 | 14,042 | 42 |
| Mask 50% of transition readings | 113 | 0 | 15 | 9,316 | 66 |
| Stale by one tick | 44 | 2 | 82 | 13,090 | 46 |
| Buffer one tick | 123 | 0 | 5 | 6,494 | 45 |

### When a correct-looking offset can be wrong

At 10% transition inversion and 50% additional erasure, on the additional cohort with four reports, the rules produced these outcomes.

| Decision rule | Correct | Wrong | Wait | Bits | Median tick |
|---|---:|---:|---:|---:|---:|
| First singleton | 91 | 6 | 31 | 10,710 | 69 |
| Also require one later informative, compatible report | 66 | 0 | 62 | 14,858 | 99.5 |
| Require a second disjoint group independently resolving to the same offset | 21 | 0 | 107 | 16,898 | 109 |
| Accept the first twice-repeated single-report singleton | 6 | 0 | 122 | 17,170 | 87 |
| Allow up to one wrong included mark | 70 | 3 | 55 | 15,062 | 105.5 |

The later informative report must exclude at least one of the 15 offsets on its own. This guard still made two wrong corrections on the original cohort under the same noise. Repeated single-report votes tolerated contradictions, and under stale readings they made 21 wrong corrections with eight reports and no other loss. Repeating a biased measurement can reinforce the error.

The one-error rule tracks exact and tolerant offset sets E and T, both initialized to all offsets. For each report, let A and B be the allowed offsets with zero and at most one mismatch respectively, using a single delay for the entire report. Update T to (T ∩ A) ∪ (E ∩ B) before replacing E with E ∩ A. When at most one included mark is wrong across all reports so far, the true shift must survive in T. This guarantee fails with more errors. Under the last table's conditions seven runs exceeded that budget and three produced wrong offsets. No oracle supplies an error count to the decision.

[Sensors over 5,000 ticks](sensors.csv) · [Results for 600 conditions](stress.csv) · [All decisions](per-clock.csv). The field pct measures contact erasure after sensing. The field errors counts wrong included marks through the last paid report. The field ack gives the last reply tick, including trials that remained undecided.

## Reproduce

Use the recordings generated by the [NGI 21 instructions](../README.md). From this directory in a Conda-enabled Command Prompt, run

~~~cmd
conda activate torment
node stress.mjs "%SAMPLES%"
python -B replay.py "%SAMPLES%"
~~~

Append --write to the Node command to regenerate the stress tables. The Python search receives the clean arms' sampled reports and independently enumerates their possible offsets. It checks the outcomes, bit counts and reply ticks for all 768 seed and loss combinations. The recorded log and extra pilot modes in pilot.csv are historical results from a separate supplied document. The public code needs no private documents.
