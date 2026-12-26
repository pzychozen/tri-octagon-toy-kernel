# NGI 13 · Passing the rhythm

[Open the interactive replay](Relay.html) · [Methods, controls and reproduction](methods.md) · [Supplied handoff](NGI_13.md) · [Pilot replay](pilot.txt)

**Yes. The receiver used the six marked openings from NGI 09 to orient itself, copied the timing from a single subsequent turn, and used it after 4,096 disconnected updates.** The same receiver then decoded 138,217 of 230,400 new signed amplitude messages. It had no teacher or correctness feedback during delivery. A blocked spring gave chance performance.

The strongest result concerns allocation. The clock learned which two routes needed service. A simple rule that deprioritized the third one did slightly better than replaying the entire rhythm on the original request mixture.

## Watch one lesson

In the [replay](Relay.html), leave **Outer 3** at 50% and switch the 45% request between O10 and O0. These are separately trained preparations. The gap in importance is between 45% and 5%. The two busiest routes can easily reverse order in a short lesson.

Choose a different starting sector and spin. The receiver must put the three durations back into material order, sometimes rejoining two fragments at the turn boundary. Compare **Immediate** with **4,096 updates later**. Their close agreement is measured. The teacher alongside B is a reference animation, disconnected during recall. The delivery panel reports all 192 histories under their recorded random starts. **After swap** shows the second half of a different stream after a hidden demand change.

## What B could work out on its own

The original geometry opens six times. Identical repetitions do not tell the listener where a revolution started. NGI 09 gives the second three openings a different harmonic and half the modulation depth. Here the receiver observes that introduction through its own spring residual, then listens to three pulses from the spinning shells.

| Test | Outcome |
|---|---:|
| Independently trained teachers | 192 |
| Starting sectors × directions per teacher | 6 × 2 |
| Correctly recovered orientation | **2,304 / 2,304** |
| 45% route ranked above 5% after the hold | **2,304 / 2,304** |
| Same longest opening as the teacher | 2,279 / 2,304 |
| Valid orientations from the teaching turn alone | 3 in every case |

The twelve replays per teacher are correlated. The six-pulse introduction costs 960 ticks in addition to the 360-tick timing lesson. It requires known frame boundaries and a stable convention linking cube sectors to shell labels. A 120° shift between bursts fooled every one of 288 stress tests. Using the introduction to redundantly encode the direction of the preference rejected all 288 of those shifts. A shared wiring error relative to the actual destination remains invisible. [Orientation proof and stress tests](orientation/README.md)

## Delivery on the same receiver

In the joined test B participated in the introduction, observed the lesson, served as the reference for two added storage triads, waited, and then received an uninterrupted stream from a new sender. The teacher was discarded. Neither side of the payload spring was reset between the 1,200 launches per history. The receiving clock sampled its local motion and inferred the sender’s relevant counter class. The decoder knew the frame times. The external routing mechanism provided the request for each packet.

| Policy | Correct signs | Accuracy | Correct per 1,000 total ticks |
|---|---:|---:|---:|
| Blocked spring | 115,237 | 50.02% | 18.56 |
| Uniform timing | 133,437 | 57.92% | 21.49 |
| Favor longest opening | 135,993 | 59.02% | 21.90 |
| **Replay held motion** | **138,217** | **59.99%** | **22.26** |
| Avoid shortest opening | 138,533 | 60.13% | 22.31 |

The copy gained **2,224 correct signs** over favoring the longest opening. The paired gain was 0.965 percentage points, with an approximate history-level 95% interval of 0.841 to 1.090 points. The shortest-opening rule gained another 316 signs over the copy, or 0.137 points, interval 0.058 to 0.216. I added this control after seeing the first teaching results. Treat it as exploratory.

All rows pay the same elapsed time. This favors comparability of schedules. It does not show that paying to teach a new clock beats starting an untrained one immediately. The [separate continuous study](stream/README.md) measured 23.27 correct per 1,000 ticks on its registered copy versus 38.95 for uniform service starting without the training and waiting cost. These scores include correct guesses.

[Joined simulation](relay.mjs) · [Per-history results](relay.csv) · [Paired comparisons](relay_summary.csv) · [Orientation and storage log](relay_log.csv)

## Why the shortest opening was so useful

Let e₀, e₁, e₂ be the unit vectors at the three window centers. They sum to zero. For demands (0.50, 0.45, 0.05) the direction that maximizes weighted open time is proportional to

    q = 0.50 e₀ + 0.45 e₁ + 0.05 e₂
      = −0.425 e₂ + 0.025 (e₀ − e₁).

The large term points away from the rare route. The smaller term distinguishes the two busy ones. The ideal direction is 54.18° from the favorite. Pointing directly away from the rare route gives 60°, capturing 99.48% of the maximum possible gain over uniform contact if the rare label is correct.

All 192 registered contact teachers had the rare route as their shortest observed opening. Only 118 had the true favorite as their longest. A compact lesson can work very well for this distribution. The result is specific to this pattern of demand.

## What paid for the gain

In a separate registered one-spring stream the copied schedule gave 60.12%, versus 59.11% for the longest and 58.10% for uniform. The second route contributed 1,730 of the 2,307 extra correct signs versus longest. Limiting each policy to exactly 90 fully covered packets per stream reduced the copy advantage over longest to 0.041 points, with an interval spanning zero. This supports **more useful opportunities to transmit** as the explanation.

A fresh 52/36/12 bank gave 59.67% on the copy, 59.35% for longest and 59.67% for avoiding shortest. Direct training on decoded bits was harder. Under the original short update rule the transferred timing gave 58.64% on that bank. A longer 5,760-visit estimate from signed outcomes gave 59.74%, at ten times the training exposure. [Fresh histories, timing mismatch, overlap and noise](stream/README.md) · [Holdout scores](stream/holdout.csv)

## Can B stop following a stale lesson?

After packet 600 I exchanged the two secondary demands without telling the controller. The copy alone had no way to observe a distribution change. A separate optional guard inspected the preceding 60 route requests at a time and paused the preference if those requests would have received less contact than under uniform motion. The guard saw no payload signs or delivery results.

| Last 600 packets | Accuracy |
|---|---:|
| Keep the original motion | 57.28% |
| Allow the request guard to pause it | 57.82% |
| Uniform throughout | 57.95% |

The guard paused after the first post-switch block in 159 of 192 histories and eventually paused in 190. It never paused on the stable bank. Its post-switch gain over the stale copy was 0.546 points, interval 0.383 to 0.709. It can reconsider the stored lesson without overwriting it. The guard still fell short of uniform in that second half.

## Preserving older learning

The isolated timing mechanism uses B plus two extra triads and explicit phase writes. In the [protected-state companion](guard/README.md), adding these three to the previous seven preserved all 192 old sign sets, margins and undo tests. Sharing a reference saved one triad in clean tests. A disturbance rotating only the three timing cells together preserved the new rhythm but broke strict undo in every shared-reference case. Rotating the five cells linked by protected relative angles together preserved all 192. Two scalar registers at matched precision reproduced the clean choices as well.

**Limits.** These are local simulations of signed payloads routed by a proposed availability rule on one spring. The routing layer knows the requested address. No three-way simultaneous channel, spontaneous imitation or native learning rule was demonstrated. The arithmetic, detector, additional cells and calibration have costs. Neither the prior research nor the native kernel, Lab, accepted reference or GitHub repository was changed.
