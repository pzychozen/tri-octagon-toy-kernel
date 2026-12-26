# NGI 15 and 16 · Which lesson fits, and when should prediction pause?

[Open the interactive replay](Rhythm.html) · [Guard and undo](guard/README.md) · [Prediction and uncertainty](prediction/README.md) · [Pilot](NGI_15.md) · [Pilot output](pilot.txt)

**A receiver can use its own spring contacts to choose between two learned motions.** It can pause prediction without losing either lesson. On random traffic it still sometimes acts on a pattern that will not continue.

![Ten turns after the pattern returns, with 140 receivers choosing reversal on the last turn](Rhythm.png)

## Try the two questions separately

1. Open the local HTML file. Select **Abrupt switch**. Compare NGI 15 with NGI 16. Doubt can protect a useful prediction during a short interruption, and the same persistence slows adjustment when a rule changes for good.
2. Choose **Pattern lost**, then **Pattern returns**. A receiver that waits on the shared favorite can still gather evidence. Ten turns into the new alternating pattern, 140 of the 192 doubt controllers predict reversal. Only 62 do so by the tenth turn of a direct switch.
3. In the lower table compare ordinary spring observations with full request addresses. A route can be quiet because nobody asked for it or because the gate hid the requests.

## How the two clocks choose

Two teaching exchanges install an ordered pair of motions in existing counter differences. Each motion deprioritizes one opening. Both can agree on a favorite while disagreeing about the other openings. The seven receiver triads then evolve for 4,096 disconnected updates.

At the start of each turn the receiver chooses its motion before the experiment draws the next world. After the turn it compares contacts per **opportunity**. Some turns expose only two eligible packets on one route and seven on another. Raw counts confound the receiver's own motion with external demand. A strict vote chooses the less requested opening to avoid. A tie supplies no preference. No context label, reward or correct message sign reaches the spring-only selector.

**NGI 15** stores both lessons, the previous vote and a three-valued tendency. **NGI 16** puts the NGI 10 confidence and surprise code inside the previous vote's angular sector. This buys finer state at the expense of angular precision. It reuses a register, leaves the tendency counter idle and adds no oscillator. On informative comparisons, agreement is +1 and reversal is −1. The confidence update is x′ = (7x + y)/8. A weak estimate (|x| ≤ 0.32), at least two surprises or a neutral previous vote sends the clock back to the shared favorite. The rule and thresholds are programmed.

## Results on fresh, protected preparations

The [pilot](pilot.txt) reproduced on Node 24.24.0, including the original 81 states, 6,561 immediate rewrites and the 15 → 34 → 119 → 126 reversal counts at turns 21–24. The following is a separate test using 192 receivers with earlier memories in use. Each 40-turn condition has 230,400 signs per policy. The three-stage condition has 552,960. The unit of comparison for uncertainty is the history.

| Requests | Favorite | NGI 15 | NGI 16 | NGI 16 minus favorite, percentage points (paired 95% interval) |
|---|---:|---:|---:|---:|
| Repeat 90% | 59.184% | 59.380% | 59.405% | +0.221 [0.119, 0.323] |
| Alternate | 59.154% | 59.678% | 59.692% | +0.538 [0.435, 0.641] |
| Independent | 59.462% | 59.097% | 59.345% | −0.117 [−0.165, −0.070] |
| Hidden abrupt change | 59.146% | 59.399% | 59.266% | +0.120 [0.038, 0.203] |
| Repeat → random → alternate | 59.340% | 59.406% | 59.481% | +0.140 [0.082, 0.199] |

**114/192** doubt controllers followed, paused and reversed in the same run, compared with **14/192** using the three-state tendency and **163/192** with full previous requests and doubt. This descriptive test was selected after the run. It requires the expected action on at least five of the last eight turns of each 32-turn segment.

On independent traffic, full addresses let the bounded selector recognize all 7,675 unambiguous past cases. It still lost 974 signs against the favorite. With the spring alone, doubt reduced the deficit from 842 signs to 270. A stricter 0.50 threshold reduced it to 70 and sacrificed gains in alternation. A confidence-only control also performed well. These experiments do not isolate an advantage of the surprise counter or a computational advantage over equivalent scalar arithmetic.

## What survived

* The [occupied memory test](guard/matrix.json) passed all 6,561 ordered replacements per layout, including disconnected holds and strict undo. These are 81 distinct four-symbol words. Only six ordered pairs of different lessons were used for the main predictions.
* The [active controller replay](guard/legacy.json) kept the original local decisions under common and independent phase turns. Only 1,751 of 5,404 previous votes survived independent group turns. The previous vote reads an angle across the two groups. Absolute phase readings and the signed product can change even when older protected signs survive.
* The [fresh study](prediction/audit.json) passed 384 strict undos after the switch and 192 further 4,096-update doubt holds. Matching scalar controls agreed on 98,304 clean decisions. Censoring excess requests made 768 paired observation histories indistinguishable through the first restored commitment despite opposite correct actions. No rule can tell these cases apart from that evidence alone.

## A separate result about the 37 points

A plane different from all three panel planes intersects each panel circumcircle in at most two points. A coincident panel contributes eight vertices, including its shared edges. A cut through the common center contains at most 6 + 6 + 1 = 13 sites. Distinct positive scales prevent simultaneous panel coincidences, so any plane contains at most 8 + 6 = 14. This excludes the proposed 35-site midpoint plane at every relative rotation. It leaves the 666 possible pairs and the original 216 count intact.

## Reproduce

These experiments use the sibling NGI folders and the Lab's existing mathematical functions. They run independently of the application. The original manuscripts and older experiments are unchanged. Use Node 24 from this folder. The commands compare the evidence without regenerating it.

~~~cmd
node pilot15.mjs ..\.. ..\NGI_14_20261226\Nine.html
node guard/bank.mjs
node guard/matrix.mjs
node guard/legacy.mjs
node guard/witness.mjs
node prediction/run.mjs
node build.mjs --check
~~~

See [prediction methods](prediction/README.md) for timing, costs, noise, missing requests, counter lag, the aperture schedule and controls. This is a synthetic, clocked simulation with calibrated observations and explicit write operations.
