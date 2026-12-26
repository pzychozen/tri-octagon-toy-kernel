# NGI 13 · One spring, 1,200 messages without a reset

[Design before evaluation](protocol.md) · [Receiver and continuous simulation](wire.mjs) · [Evaluation](run.mjs) · [Main results](summary.csv) · [Per-history counts](histories.csv) · [Route errors](routes.csv) · [Fresh demand](holdout.csv)

**A timing rule recovered after 4,096 reward-free updates routed fresh signed amplitude messages through the 042 spring.** With one sender and one receiver running continuously, the retained copy recovered 138,505 of 230,400 signs. Keeping the longest observed opening recovered 136,198. The extra 2,307 correct signs came largely from serving the second route more often. A simpler rule that steers away from the shortest opening did slightly better still.

## What changed from the pilot

The [pilot](../NGI_13.md) prepares fresh states for each sign. Here the motion coefficients from [the teacher study](../teachers.csv) are fixed at deployment. A separate payload pair is prepared once per stream. Its oscillators, shell position, velocity and counters all carry forward. The teacher, training rewards and previous signs are unavailable to the receiver. The decoder has no target label, demand weights, angular origin, geometric mask or true sender trajectory.

There are 192 trained histories. Each gets a new stream of 1,200 random signs, a random initial slot out of 360, known counter calibrations drawn from 0–3, and route requests drawn from that history's hidden 50%, 45%, 5% distribution. Route, sign and observation noise are paired across policies. A launch occurs every 12 ticks. The requested route controls which one of O3, O10 or O0 against I1 may enable the **same** spring. This is an externally addressed availability switch. The receiver decodes a sign. It does not infer a route or carry three simultaneous independent message channels.

Each sign multiplies all three sender amplitudes by 1 ± 0.01 once at launch. Before updating either state, the simulator samples the sender's old shell position and computes the force. The [Lab spring update](../../../notebook/TriOcta_Lab/web/portal-gate-math.js) runs with both accumulators clamped to zero and no gain. A check against the supplied isolated writer agrees for all 16 initial counter pairs and both signs.

### What the receiver pays for

The endpoint control uses the supplied two fully open, isolated sign templates for each counter pair and one final noisy position and velocity. The new receiver reads its own noisy position and velocity at the start and after every tick. It knows its exact local drive z, packet boundaries and the calibrated sender counter. Each h and v observation gets independent Gaussian noise of standard deviation 10⁻⁹. No noise is injected into the dynamical update.

1. Subtract the predicted free velocity from the measured next velocity. Choose whichever residual is closer, zero or −0.1(h−h*). The latter approximates an active spring at unit source proximity. This detector was fixed before evaluation. It recovered all 12-bit spring masks on the primary stream, including those with no signal. This is a strong sensor assumption.
2. Starting at the measured receiver state, forecast two 12-step paths through those inferred openings. The two source proximity traces are generated once from clean isolated positive and negative impulses at the four drive phases. They do not know earlier bits. The local drive is taken from the receiver.
3. Select the smaller summed squared error over the receiver's 12 observed positions and velocities. Exact ties use independent random guesses. No future samples enter. The sign estimate cannot feed back into the channel.

This uses more measurements, local arithmetic and stronger timing assumptions than the endpoint control. The four sender phases suffice because the free drive repeats every four ticks. The detector does not recover missing counter registration. The [source fingerprints](protocol.json) and seeds in the code specify this calibration.

## Continuous signed outcomes

| Motion | Correct signs | Local trajectory | Endpoint only | Correct per 1,000 total ticks |
|---|---:|---:|---:|---:|
| Uniform, equal elapsed time | 133,858 | 58.10% | 51.10% | 22.49 |
| Longest measured opening | 136,198 | 59.11% | 51.32% | 22.89 |
| True favorite supplied | 136,685 | 59.33% | 51.24% | 22.97 |
| Retained copy | 138,505 | 60.12% | 51.49% | 23.27 |
| Teacher | 138,533 | 60.13% | 51.48% | 23.28 |
| Avoid shortest measured opening | 138,850 | 60.26% | 51.50% | 23.33 |

The copy beats the measured longest opening by **1.001 percentage points** with a paired 95% interval of **0.872 to 1.130**. The copy minus teacher difference is −0.012 points [−0.045, 0.021]. Immediate readback and the two ordinary scalar coefficients produced exactly the same schedule masks as the held copy in every history. Avoiding the shortest opening was added after seeing the main comparison. The copy trails it by 0.150 points [0.058, 0.241]. Intervals use one paired mean per independent training history and a t multiplier of 1.972. There are no multiple-comparison corrections.

Of 48,495 packets with at least one enabled tick, 47,214 signs were correct (97.36%). The other 181,905 packets received no spring contact and produced 91,291 correct guesses. Conditional accuracy alone would exaggerate delivery. The primary comparison scores all packets.

| Demand rank | Requests | Errors using longest | Errors using copy | Mistakes saved |
|---|---:|---:|---:|---:|
| First | 115,090 | 46,061 | 45,243 | 818 |
| Second | 103,844 | 43,126 | 41,396 | 1,730 |
| Third | 11,466 | 5,015 | 5,256 | −241 |

### Costs and an equal-contact control

For each 1,200-bit stream, 3,500 preparation ticks, 8,640 training ticks, 360 teaching ticks and 4,096 disconnected ticks precede 14,400 payload ticks. The full 30,996 ticks include waiting and assume parallel preparation. This convention counts elapsed clock updates, excluding per-cell arithmetic, offline template construction, hardware and any extra orientation handshake. A copy needs two additional phase triads. All timing-only motions have identical total continuous opening fraction summed across routes. Actual usage depends on demand.

The copy gives 0.023273 correct signs per elapsed tick, or 0.003916 above the rate of fair guessing. The longest control gives 0.022886 or 0.003528 above guessing. Their paired rate difference is 0.000388 [0.000338, 0.000438]. **Immediate uniform use** can omit training, teaching and waiting. At this horizon it achieves 0.038948 correct per tick and 0.005429 above chance. Buying a lesson solely for these packets loses on elapsed time.

The retained motion used 497,737 spring ticks across all histories, compared with 444,811 for the longest control. In an exploratory follow-up, a causal scheduler admitted only the first 90 requests per history whose entire upcoming 12-tick window was eligible. It can determine that from its own schedule and the current request. The cap was chosen after inspecting achievable counts. No other launches could enable the spring. Each policy then spent exactly 207,360 spring ticks. The copy scored 53.820%, longest 53.779% and uniform 53.816%. The copy minus longest interval spans zero at +0.041 points [−0.023, 0.105]. This supports an opportunity advantage under this intervention. No per-contact advantage has been established.

## Failures and timing

| Modification to retained timing | Trajectory accuracy |
|---|---:|
| Random initial sector, aligned packet boundaries | 60.12% |
| Fixed geometric start | 60.20% |
| 120° deployment error | 57.14% |
| Sender calibration off by one tick | 50.22% |
| Receiver reads one tick late | 58.25% |
| Receiver reads six ticks late | 57.82% |
| Drop 10% of enabled ticks independently | 60.10% |
| Readout noise 10⁻¹⁰ / 10⁻⁸ | 60.42% / 54.58% |
| No spring / common phase impulses only | 50.11% / 50.11% |
| Continuously enabled spring | 98.99% |
| Launch every 24 ticks | 60.21% |
| Launch every 6 ticks, overlapping | 62.69% |

Late windows can include another launch. With overlap, the spring uses the union of pending eligibility masks, never double strength. Of 181,532 packets with no opening on their own route, 37,335 had another request open the spring during their readout. They scored 29,487 correct (78.98%). Overlap can carry a sign under the wrong route. The apparent gain cannot establish independent routing. The no-spring and common-phase tests use the same demand and noise draws. Their intervals include chance. Always-open behavior reflects a much larger contact budget.

## Fresh schedules and demand

[Follow-up evaluator](holdout.mjs) · [Aggregate results](holdout.csv) · [History-level results](holdout_histories.csv)

With the frozen receiver, 192 fresh preparations at a 52%, 36%, 12% split and new random streams, the contact-trained copy scored 59.668%. Its advantage over the measured longest opening was 0.319 points [0.212, 0.426]. Avoiding the shortest route also gave 59.668%, with copy minus avoidance −0.0004 points [−0.110, 0.109].

The other four conditions use the [separate outcome-training rules](../packets.mjs) with independent calibration packets in training and continuous deployment here. Direct decoding feedback gave 58.64%, centered feedback 58.85%, the 24-turn fixed-speed estimate 58.91% and the 240-turn estimate 59.74%. The last option charges 86,400 training ticks. Evaluation uses the same held-out requests and noise across modes. These conditions share a bank and should not be combined as independent repetitions.

## Reproduction

Use a Conda-enabled Command Prompt in this directory. The checkout includes [teachers.csv](../teachers.csv) and [frozen.csv](../frozen.csv). The [protocol](protocol.json) pins the Lab sources and the local wire implementation. Moving these studies inside the repository changed two imports in `wire.mjs`. Its historical SHA-256 was `a5cb535f04f6fdd756ea229f1a88d64fa3375709e0d89f315e17e79c40cbea18`.

~~~cmd
conda activate torment
node run.mjs
node holdout.mjs
~~~

Each script checks its stored results by default. Supplying `--save` regenerates its own output files. These simulations operate only on local copies of prepared states and never write to the native kernel.
