# NGI 19 · Listening again

[Open the interactive replay](Listen.html) · [Mathematical notes](theory.md)

**A pole can help choose a route while meetings continue. Once meetings stop, the clock needs another opportunity to act.** In these replays a temporary change of direction recovered 116 additional matches in 256 runs. The condition that mattered most was waiting for the current route to stop working. A separate inner listener could wake the outer clock, but sometimes the only useful packet had already gone by.

These are two separate observer experiments on frozen trajectories. The intervention rules, access to comparisons, feedback, timers and spring switch are explicit additions. No native kernel, Lab, Lean or public repository changes. The tests measure return matching under specified synthetic preparations. They do not establish autonomous curiosity, learning of the scheduling rule or source identification.

## From a cue to a decision

Write x for the current normalized complex triad, C = |x₀+x₁+x₂|²/3 and Q = (2C−1)². For the isolated graph at g = 2/3 the odd step is 2P−I, with P the balanced-axis projector, so its squared self-overlap is exactly Q. In full dynamics at g = 0.6625 the observer treats Q ≥ 0.99 as a cue. A delivered packet passes the original relative test when its squared complex overlap with the arrival state is at least 0.99. A genuine packet comes from the recorded trajectory at launch. A foreign packet comes from another preparation at the same tick.

The [pilot audit](pilot/README.md) reproduced the supplied comparison. Python and JavaScript agreed on the tick lists for 1,824 routes and all 480 read-window fields. At flight time 15 the cue and verdict rules selected identical passing packets in the original 160 runs (16,352) and the next 128 (12,552). At delays 13 and 17 the cue lost/gained 6/8 and 10/9 packets. Substituting Q for the content test on the original verdict schedules would miss 422 matches and promote 298 failures. A well-placed periodic read also found 1,348 detectable bursts against 1,315 for the cue with a deadline. The best offset was chosen retrospectively.

### Three ways to miss something

1. A contact occurred but no one inspected it. An occasional reader can help.
2. A flight missed the listening end. More checks at the same time cannot make it arrive.
3. No further same-gap meeting occurs. With fixed incoming flights and no other actuator, changing the pole policy cannot alter this future. The first differing action would need a meeting and would have identical prior flights. See [the derivation and limits](theory.md).

## 1 · Can the pole and Q bring a route back?

Each 5,000-sample replay uses the 047 Exchange observer, g = 0.6625, ε = 0.003, λ = 0, independent fits, scale 0.84, 30° relative offset, 30° start, 12 ticks per turn, 82° reach and 15 ticks in flight unless varied. Z selects an end and nearest letter, at 90° + 120°j. An active source always launches. The two directions select −120° or +120°. A same-gap meeting means the arrival reaches the letter being used for the current launch. The original pole can reverse only there.

**Within this restriction** one legal reversal did restore access. On seed 8149, after eight failed flights from that end, Q = 0.997077 at tick 502. A meeting allowed a positive turn from lower A, reaching upper B at 517. The other turn would have missed. There were 12 such immediate genuine recoveries under flipping only at high Q versus 17 under flipping at every meeting. This local comparison alone does not measure the full policy.

Across seeds 8110–8237 and 9100–9227, always flipping gave 24,321 genuine passes. Holding the poles gave 25,075, flipping when Q was high gave 24,534, and using Q to choose a lower direction while keeping the upper negative gave 26,375. At high Q, setting the current pole opposite the remote one gave 26,913. Doing that regardless of Q gave 26,952. Both latter rules require access to both signs. Once opposed, they stay opposed. **That is at most one reversal per run.** It does not provide repeated exploration. All results in this paragraph precede the extra probe.

[Full routes](routing.csv) · [Legal recoveries](legal.csv) · [Seed 8166](witness.csv)

### Pay for a single change of direction

We held the two-pole high-Q rule fixed as the starting point (align). After prior contact and eight consecutive failed flights from a source, we compared separate replays of a one-departure reversal. The stored pole remains unchanged. Later meetings are recomputed. Each source is a separate fork from the same baseline. Among 140 full eight-opportunity blocks, probing first, last or at the first high Q with a last-slot deadline each cost 140 changes and recovered 32, 29 and 32 genuine matches. They added 45, 39 and 41 foreign matches in the alternative traffic replay. Dropping the deadline recovered 32 with 33 probes, 889 cue checks and 21 foreign matches. This last policy spent a different budget. Complete blocks are a retrospective subset.

[Paired forks](probes.csv) · [Individual alternatives](choices.csv)

### Repeated attempts on new runs

For turn k, use paired slot k mod 6, with slot = floor((t mod 12)/2). Permit at most one temporary opposite turn in that slot. The alternative destination must previously have received a contact and gone at least eight completed flights from this source without another. Require opposite poles and Q ≥ 0.99. The guarded version **also requires eight consecutive failures to reach any letter from this source after earlier contact**. Each attempt redirects an existing departure and may cost two switch transitions to set and restore. This needs contact feedback, remembered gap ages, a miss counter and a temporary routing override. The controller never reads an in-flight verdict, future Z or origin label. A quiet route here means missing contacts, not repeated rejection.

The first 128 runs (10100–10227) lost 185 passes with only the destination test and gained 55 with the extra safeguard. On 128 subsequent runs (12100–12227) the same rules lost 166 and gained 61. All 326,395 launches matured in each combined replay.

| Policy | Extra Q evaluations | Redirects | Reached | Genuine passes | Change | Change with neighbour payloads |
|---|---:|---:|---:|---:|---:|---:|
| No override | 0 | 0 | 0 | 24,245 | 0 | 0 |
| Destination only, poles and Q | 40,529 | 925 | 324 | 23,894 | −351 | −294 |
| Guarded, no further filter | 0 | 8,751 | 8,663 | 24,361 | +116 | +3,861 |
| Guarded, sparse periodic | 0 | 125 | 125 | 24,248 | +3 | +57 |
| Guarded, neighbour Q | 19,277 | 198 | 188 | 24,277 | +32 | +55 |
| Guarded, own Q | 19,362 | 134 | 122 | 24,361 | +116 | +48 |
| Guarded, poles and own Q | 19,089 | 130 | 122 | 24,361 | +116 | +48 |

The sparse comparator takes every 157th eligible opportunity with a fixed seed-dependent offset. Its budget is approximate. Q counts are logical reads above the base policy. The offline evaluator precomputes values. Foreign tests substitute seed XOR 1, holding routing fixed. Positive foreign changes indicate extra false accepts. The nominal gain of 116 is about 0.48% over 24,245. At equal prices for own gains and false accepts only 68 remain before paying for the 130 reroutes and 19,089 checks. That arithmetic weights two alternative traffic streams equally.

**The poles saved four attempts and no extra matches over Q with the same safeguard.** Only 23 of 256 runs gained and the others tied. Of 3,151 useful flights missed on the baseline, 3,035 remained missed. No override occurred at a same-gap meeting, and none of those 130 original choices would have reached the destination end within angular reach. Every gain came from lower A to upper B. A 120° rotation of the recorded horizontal Z vector cycled the first cohort’s 55 gains to lower B to upper C. At −15° the gain vanished. At +15° and +30° it fell to 26 and 40. Across both cohorts, changing flight time to 13 or 17 gave 0 or 2 extra passes. Starting at 0° gave zero. The g = 0.6600 control made no guarded attempts in 64 runs.

[Replays](revisit.csv) · [130 decisions](wake-log.csv) · [Bearing sweep](rotate.csv)

## 2 · Can the inner Tri-Octagon wake the outer one?

The inner listener samples one of the six openings per turn while the outer one sleeps. A passing inner check enables the original one-way Research 042 Z spring for one step. Two evolving portal states have separate preparations and both accumulators disabled. The outer clock detects a change in its own velocity residual at the expected slot. A detection starts 24 listening ticks on the next tick. The trigger packet never transfers. We assume inner access to the eligible comparison, a shared schedule, a calibrated threshold and this added switch. The clocks continue to evolve while asleep.

**Try seed 8166 in the viewer.** Lower slot 3 catches tick 162, wakes the outer clock at 163, and the outer clock hears 174 and 186. The last packet at 198 wakes it again too late. Cycling the lower slot first catches 186, leaving time to hear 198. An upper-only poll misses this example.

For the wider test we used the side-only route and cycled the upper slot, where 6,002 of 6,272 contacts fell. Of 128 preparations, 98 had at least 64 contacts. Each received 48 overlapping four-contact bursts in its first 64 contacts. These 4,704 scenarios reuse trajectories. Only 2,685 contained a genuine packet passing the relative test. The background was empty.

| Method | Inner checks | Outer checks | Useful bursts heard outside | Genuine packets heard outside |
|---|---:|---:|---:|---:|
| Direct periodic | 0 | 46,944 | 1,547 | 1,578 |
| Inner alarm | 46,332 | 9,611 | 1,150 | 2,250 |
| Direct trigger and 24-tick bout | 0 | 55,943 | 1,547 | 3,797 |

At measurement noise σ = 10⁻⁹, all 1,547 pulses arrived with no extra alarms. In 397 cases there was no subsequent passing packet. Another 1,138 useful bursts never triggered a pulse. The alarm cost 109,113 residual samples, 1,547 spring pulses and 1,341,168 paired updates in addition to content checks. It shifts work away from outer content inspection. We found no total cost advantage at equal unit prices. Blocking the spring or listening one tick late lost every alarm. Pure foreign traffic triggered 349 unwanted alarms across all 98 calendars.

[Opening tests](sentinel/README.md) · [Spring equations and controls](sentinel/spring.md) · [Spring results](sentinel/spring.csv)

## 3 · Does hearing a return tell us whose it was?

Of the 122 redirected contacts, 45 passed both the genuine and neighbouring payload tests in separate replays. We tried three existing 047 checks together after routing. Relative shape requires squared overlap ≥ 0.99. Bearing requires squared positive real overlap ≥ 0.30. Parity applies the balanced-axis half-turn for odd flight time before testing squared overlap ≥ 0.995. We kept the original thresholds. The three-way intersection is a new grading rule.

On the first 122 contacts it kept all 116 genuine matches and reduced 48 neighbouring matches to zero. We froze the rule and generated 128 **new** trajectories, seeds 14100–14227. Four had zero contacts and remain in the ledger. Each row reuses the same contacts with each payload substituted separately.

| Fresh payload | Contacts | Shape alone | All three |
|---|---:|---:|---:|
| Own | 76,059 | 12,944 | 12,944 |
| Neighbour | 76,059 | 40,761 | 2,846 |
| Other seed, cyclic offset 47 | 76,059 | 34,266 | 3,719 |
| Own rotated 90° in complex phase | 76,059 | 12,944 | 0 |
| Own on redirected contacts | 86 | 81 | 81 |
| Neighbour on redirected contacts | 86 | 16 | 4 |

**The initial zero failed to generalize.** The combined check retained every existing genuine match under the aligned reference, yet it lost them all after a quarter-turn of the payload. Absolute bearing is doing useful work at a real cost. These are correlated synthetic comparisons. They do not establish provenance. We did not feed this additional filter back into the spring experiment.

[Original matched contacts](identity.csv) · [Fresh test and cross-check](holdout.csv)

## Next question

Can the two clocks establish a relative bearing reference cheaply enough to keep the extra discrimination if their phase origins drift independently? Give the foreign clock the same chance to align. Measure how many bursts remain by the time a second comparison becomes possible. A single phase-invariant comparison cannot determine which of two payloads differing only by a common phase was sent.

## Local reproduction

Use a Conda-enabled Command Prompt in this folder with a fresh disposable SAMPLES directory. These commands verify existing outputs. Append --write to each Node experiment to generate its CSVs in a fresh copy. The [pilot](pilot/README.md) includes an independent Python reconstruction of the three routing rules.

~~~cmd
conda activate torment
set "SAMPLES=%TEMP%\NGI19-%RANDOM%-%RANDOM%"
python -B ..\NGI_18_Encounter\prepare.py "%SAMPLES%"
python -B ..\NGI_18_Encounter\prepare.py "%SAMPLES%" --replicate
python -B generate.py "%SAMPLES%"
python -B generate.py "%SAMPLES%" --final
python -B generate.py "%SAMPLES%" --repeat
python -B generate.py "%SAMPLES%" --identity
node forks.mjs "%SAMPLES%"
node revisit.mjs "%SAMPLES%"
node rotate.mjs "%SAMPLES%"
node identity.mjs "%SAMPLES%"
node holdout.mjs "%SAMPLES%"
node sentinel/check.mjs "%SAMPLES%"
node sentinel/spring.mjs "%SAMPLES%"
python -B pilot\verify.py "%SAMPLES%"
python -B audit.py
python -B viewer.py
node browser.mjs
~~~

The final browser check is optional. It uses Firefox with a temporary profile. Set `FIREFOX_BIN` to an alternate executable path if needed. The separate spring script imports the [NGI 07 implementation](../NGI_07_20261225/gate/spring.mjs) and the [Lab](../../notebook/TriOcta_Lab) from this checkout.
