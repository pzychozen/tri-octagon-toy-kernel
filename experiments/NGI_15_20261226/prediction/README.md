# NGI 15 and 16 · Choosing a lesson and pausing prediction

**Yes, the receiver can often choose a useful lesson from the spring alone.** It can also fall back to the shared favorite while continuing to listen. In one 96-turn experiment, 114 of 192 receivers followed the recent lesson, paused during random traffic, then began predicting the opposite lesson. The simpler NGI 15 tendency did all three on 14 of the same 192 preparations.

The price is a finer readout of an existing angle. This is an isolated, explicitly programmed selector with an ideal local reader and writer. All seven occupied faces keep evolving. No changes to the native kernel, Lab, portal equations or older studies are required.

## What the receiver knew

The initial conditions in [the enrollment bank](../guard/bank.json) come from two actual teaching exchanges per protected receiver and a 4,096-update disconnection. There are 32 histories per ordered pair of distinct lessons. The service receiver is face 2. The two counter differences `(c6−c3) mod 3` and `(c2−c3) mod 3` store two openings to **avoid**, a and b. The third opening is the common favorite. Both lessons stay in place throughout normal service.

Each turn has 360 updates. Thirty independent signs modulate one continuous sender by ±1% every 12 updates. Its old proximity enters the existing spring through the selected route's geometric mask. Gaussian errors on position and velocity have standard deviation 10⁻⁹ unless specified. The decoder also uses its own drive z, parity calibration and a fair tie coin. No true signs or reward reach it.

1. Every uncued selector commits its motion before the environment draws the next hidden world. The supplied-cue control commits afterwards.
2. Ordinary traffic requests the favorite with probability 0.50. Of the other routes, the one to avoid receives 0.05 and its alternative receives 0.45.
3. The spring selector knows its own opening calendar. At the first eligible sample of each packet, it counts a measured contact from the local force residual. No packet intersects two route windows. It compares hits per eligible packet on a and b, voting for the less requested opening. For example, one motion offers only 2, 6 and 7 eligible packets on the three routes. Comparing raw totals would bias the vote.
4. A tie stores a neutral vote. Only two adjacent definite votes give a new observation y, +1 for agreement or −1 for disagreement. Ties leave tendency and confidence unchanged. A neutral last vote always selects the shared favorite when the lessons differ.

The address controls receive the actual request histogram **after** each turn. This extra observation bypasses missed contacts. It never reveals the next world. The supplied-cue control receives the current lesson directly. All arms share the same demand, signs, noise and tie coins within a history.

## Two geometric implementations

- **NGI 15** stores the previous vote v in the 120° sector of the face 3 minus face 1 angle. The tendency t in {−1,0,+1} is `(c4−c1) mod 3 − 1`. Each observation updates `t ← clamp(t+y,−1,1)`. Positive follows the last vote, negative reverses it, and zero uses the shared favorite.
- **NGI 16** keeps that vote sector and sets its internal offset to `(encode(x,n)−π)/3` using the [NGI 10 angular code](../../NGI_10_20261225/angle/clock.mjs). A common turn of faces 2, 3 and 6 writes the angle. The inverse uses the local phase difference and the sector, leaving 5° nominal clearance from its edge. This replaces the prior within-sector offset. It requires a continuous angular coordinate and calibrated rotations. The tendency counter is unused in this version.

Confidence starts at zero and updates to `(7x+y)/8`. A contradiction with `xy < −0.20` advances the surprise count modulo four, otherwise an informative observation resets it to zero. The NGI 10 check condition `|x| ≤ 0.32` or `n ≥ 2` now means use the shared favorite. Otherwise the sign of x selects follow or reverse. Listening continues during fallback. The thresholds are inherited design choices. No paid probe or teacher is consulted.

## Results

Each 40-turn row covers 230,400 signed messages per policy. The final row covers 552,960. Entries are percent correct. The final column gives the paired difference in percentage points between geometric doubt and the shared favorite, with a normal 95% interval across the 192 history differences. These are exploratory comparisons with no adjustment for multiple tests.

| Traffic | Favorite | NGI 15 | NGI 16 | Address + doubt | Supplied cue | NGI 16 gain [interval] |
|---|---:|---:|---:|---:|---:|---:|
| 90% repeat | 59.184 | 59.380 | 59.405 | 59.533 | 59.916 | +0.221 [0.119, 0.323] |
| Alternate | 59.154 | 59.678 | 59.692 | 59.963 | 60.033 | +0.538 [0.435, 0.641] |
| Independent worlds | 59.462 | 59.097 | 59.345 | 59.358 | 60.203 | −0.117 [−0.165, −0.070] |
| Repeat to alternate, hidden change on turn 17–25 | 59.146 | 59.399 | 59.266 | 59.493 | 59.987 | +0.120 [0.038, 0.203] |
| Repeat, independent, alternate, 32 turns each | 59.340 | 59.406 | 59.481 | 59.604 | 60.105 | +0.140 [0.082, 0.199] |

**Present recognition can be excellent even when the next choice is unpredictable.** Given every previous request address in the independent case, the bounded controller correctly identified 7,675 of 7,675 definite votes with five ties. It still lost 974 signs against the shared favorite. Spring-only doubt reduced the bounded spring controller's loss from 842 signs to 270. A scalar threshold of 0.50 reduced it to 70, at a cost in alternating traffic.

The slower response also matters. On the first changed turn of the abrupt switch, 151 of 192 doubt controllers still followed the previous vote. Only 62 chose reversal by the tenth changed turn. With a random period between the two patterns, 140 chose reversal by the tenth alternating turn. Over all 96 turns, doubt gained 410 correct signs over the bounded tendency, +0.074 points [0.031, 0.118]. Much of the benefit also appears in the confidence-only control. The surprise counter alone has no demonstrated general advantage.

The [recovery counts](recovery.csv) use a descriptive, post-hoc criterion. The same receiver must follow, fall back and reverse on at least five of the final eight turns of each respective segment. Full address access plus doubt achieved all three in 163/192. A controller can recognize a pattern and still misread an individual lesson.

## Limits and negative controls

- Two worlds can hide opposite demands. In both, deliver only the common 0.50, 0.05, 0.05 portions of the request distribution for 40 turns. Censor the extra 0.40 on whichever secondary link is busier. Under paired random draws, the spring sees identical delivered routes, signs and disturbances. By induction each next motion and local observation agrees. On turn 41 the excess is restored. All 768 pairs across four uncued policies matched in measured contact masks, votes and actions through the first restored commitment. The supplied lesson differed in every pair. A local reader cannot reliably infer which link will recover from these histories alone.
- Under weaker separation (0.52, 0.12, 0.36), doubt lost 0.109 points to the shared favorite. With different favorites (0.35, 0.05, 0.60), it gained 1.008 points over the original fallback. For equal lessons, a deliberate counter rewrite makes both labels a and demand fixed. Every tested policy then selects a.
- Fault tests use 90% repeat traffic. They include repeating the previous packet address with probability 0.75, dropping 25% of packets, losing 90% on route a, and raising measurement noise on a to 10⁻⁵. Unequal noise cost doubt 0.368 points against the favorite. A cue cannot undo a bad channel.
- A common 11.9° outer rotation before each subsequent turn cost doubt 0.360 points against the favorite. Lagging face 6's counter once by one tick produced 3,849 wrong lesson reads per geometric arm. Scalar controls do not experience these two storage faults.
- Matched scalar versions agreed on all 98,304 clean action checks and all history score totals. The largest change in the five protected angle gaps was below 1.3 × 10⁻¹⁴ radians. Both geometric arms passed all 384 strict undo checks after the abrupt switch experiment. After the 96-turn test, all 192 doubt states survived another 4,096 disconnected updates with confidence error below 1.7 × 10⁻¹⁵. Absolute phases may change. These results cover the occupied inspector layout and the indicated observations.

## Evidence and replay

Run Node 24 in this folder. The bank check and replay compare the checked-in evidence without writing. To regenerate the local prediction tables, set `NGI15_SAVE=1` for the second command. Byte-level floating point agreement may depend on runtime.

```cmd
node ..\guard\bank.mjs
node run.mjs
```

[Outcomes](outcomes.csv) includes the complete controls. `one` keeps lesson A, `uniform` has no preferred direction, `strict` uses the 0.50 threshold, `noAlarm` omits the surprise trigger, and `rate` discounts two numerical hit-rate scores by 7/8 per turn. `right` and `wrong` grade lesson selection. `abstain` counts motions that select neither lesson. `votes` excludes ties. `alarm` counts definite votes with two or more surprises and confidence above 0.32. Blank score differences indicate no matched scalar test. [Histories](histories.csv) contains correct signs per preparation. Blank cells mean the control was omitted. [Phases](phases.csv) aligns the first ten changed turns with offset zero at the switch. [Audit](audit.json) records preservation checks.

All policies pay the same 22,981 updates before service. This includes parallel teacher training and receiver preparation, two 1,320-update exchanges, and 4,096 disconnected updates. Add 360 per turn. `per1000` counts correct signs per thousand updates. `per1000Undo` adds a hypothetical 4,421 updates to each run. `per1000WithTests` adds only the actual strict undo or post-service hold where performed. These are simulated elapsed updates. Counter edits, calibrated angular writes, local computation and external address or cue delivery have no assigned latency. They are explicit assumptions about available operations.
