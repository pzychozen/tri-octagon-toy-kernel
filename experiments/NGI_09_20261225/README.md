# NGI 09 · Six openings and a reason to check again

[Open the interactive experiment](Six_openings.html) · [Decision study](decisions.md) · [Six-opening mathematics](six/README.md) · [Storage tests](storage/README.md) · [NGI 08 event audit](guard/README.md)

**Both proposals worked under explicit assumptions in the standalone simulation.** A receiver can use six durations to infer the starting sector and sense of rotation. The inner clock can also forecast the result of a choice and use a delayed report from the outer clock to revise its opinion of one adviser while leaving the other alone.

The main failures define the limits. Uniform repetition gave 1,440 ambiguous turns out of 1,440. The improved timing pattern still gave 103 inaccurate phase estimates under within-turn drift. Directly writing opinions into the two existing gaps broke all 852 tested boundary pairs. Acting on prediction errors reduced mistakes after a reversal but cost extra inspections. Scores stored as numbers made the same decisions.

## What to try

1. Open [Six openings](Six_openings.html) in a browser. At −30°, choose **Repeat the first three**, then **Double angle · equal depth**, then **Double angle · half depth**. Only the last of those three resolves the ambiguity. Reverse the spin and start at any of the six sectors.
2. Select **Changing advice**. History 2 opens at visit 44. A's hidden reliability has just reversed. The chosen route had an 86.6% forecast and missed the deadline. The next estimate drops to 75.8%. Step forward to see the check. The plot shows information available to the external grader. The clock has no change marker.
3. Switch to adviser B and compare. In the paired study the other adviser made exactly the same decisions with or without A's reversal.

The viewer is a replay of 192 measured timing examples and 128 fresh navigation histories. It writes nothing to the Lab. The sector arcs show duration, not a change in physical panel width. The timing view and decision view represent distinct experiments.

## 1. Can the second three openings identify the first?

The gate itself repeats at 60°. The oriented cube has more information. The order of the three cube-axis projections on panel 0 changes at each boundary. That gives the sender six local labels. The mapping to $A,B,C,A',B',C'$ is a chosen registration.

Let $w$ be the current inner face gap. The first three openings use $w$. The second three use $2w+30°$ from a temporary product of local harmonic components. Halve the depth of speed modulation on that second trio from 0.75 to 0.375. Scale remains fixed at $(1+\sqrt3)/3$. The spring conducts throughout geometric contact. Only measured durations reach the decoder.

For a shared period $T$ per sector, both trios sum to $3T/2$. Even when the start and spin are unknown,

$$
\boxed{T=\frac{D_1+D_2+D_3+D_4+D_5+D_6}{3}}.
$$

The listener tests all twelve possible orders and requires a unique fit to all six pulses. The repeated geometry alone cannot determine which half came first. At −30°, even a doubled phase plus 30° gives the same phase again. Changing the second modulation depth distinguishes those halves.

| Six complete pulses | Correct | Declined | Wrong |
|---|---:|---:|---:|
| Repeat the first trio | 0 | 1,440 | 0 |
| Double angle at equal depth, nominal | 1,176 | 264 | 0 |
| Double angle at half depth, nominal | 1,440 | 0 | 0 |
| Same rule with fixed ±5% period mismatch, pooled | 1,152 | 0 | 0 |
| Same rule with −5% to +5% drift during one turn | 126 | 347 | 103 |
| Same rule with a sudden one-slot displacement | 0 | 560 | 16 |

The half-depth rule correctly read the first sector, spin and phase in **2,592 of 2,592** constant-period cases above. A known 30° reference at matched cost did equally well there. In all 103 drift failures, the sector and spin were right and the phase exceeded the tolerance. A full turn took 900 updates at nominal speed within a 960-update listening interval. No grant is included. The receiver needs a burst containing six complete pulses. This does not solve arbitrary clipping, unrestricted relabelling or absolute orientation.

[The detailed report](six/README.md) includes an all-phase separation argument under bounded sampling errors, live tests, explicit counterexamples and the corrected preparation check. The speed control and decoding rules are additions to the observational experiment.

## 2. Can a prediction error change what the clocks trust?

At each fork the learner receives one labelled recommendation. It selects a road or pays for an independent environmental check before selecting. The outer observer later sees only whether the chosen road arrived within budget. Even a correct decision sometimes ends late, because both roads can fail.

With $r$ the forecast for the chosen route and $Y$ its observed arrival bit, the outer observer computes $e=Y-r$. If $|e|>0.60$, it asks for an independent check on that adviser's next visit. Separate scores learn from outcomes using a rate of $1/8$. The thresholds and cost were fixed before the fresh comparison.

| Hidden reversal, 128 paired histories | Outcome |
|---|---:|
| All decisions | 32,768 |
| Avoidable errors, uncertainty only | 1,573 |
| Avoidable errors, uncertainty plus surprise | 1,444 |
| Additional checks | 3,629 |
| Changed adviser, median visits to four consecutive correct estimate signs | 10 |
| Unchanged adviser, identical paired decisions | 16,384 / 16,384 |
| Decisions differing from two numerical scores | 0 |

The strongest benefit was immediately after a reversal. In the first 16 visits to A, avoidable errors fell from 336 to 193 out of 2,048. Across all decisions, checks cost more than the saved mistakes at the selected price. With exactly 4,096 checks per policy, choosing when to spend them using uncertainty and surprise produced 1,861 errors, versus 1,979 for random placement and 1,996 for periodic placement.

**What was learned is the expected result of acting on advice.** The learner still needs the external outcome, a source address, a cost model and a programmed rule for when to ask. The experiment found no representational advantage over two numerical scores. The advisory layer has no authority to overrule the NGI 08 write guard.

## 3. Can this coexist with what the clock already knows?

The two original relative phases already carry the learned bearing and signed opening. A direct opinion update damaged 218 protected sign patterns and 396 guards on the first step. [The storage study](storage/README.md) tested eleven placements and controls. Adding one extra triad per clock worked in that test. A 5° slip of the shared original reference damaged the score and the old boundaries in all 852 histories.

I also tested the requested division of labour directly in [a six-triad simulation](together.mjs). For this version both additional triads are at the **inner** clock, one for each adviser's estimate. They share the existing inner second face as a reference. The existing four faces still carry their earlier geometry. The guard authorizes an initial write and a final undo. Opinion updates only turn the two extra faces.

The inner clock sends a quantized forecast using the 150-update NGI 08 spring channel. The outer clock chooses the route, observes its outcome, calculates the discrepancy and returns one feedback bit in 25 updates. On each subsequent visit the outer controller can request a check. This comparison uses the older aligned transport in both directions. The six-duration orientation diagnostic was not given write authority.

| Combined test on 32 fresh histories | Measurement |
|---|---:|
| Forecast and feedback exchanges | 8,192 |
| Disagreements with the separate matched relay | 0 |
| Paid inspections / avoidable route errors | 1,799 / 366 |
| Free holds of 4,096 updates | 8,192 |
| Lost boundaries, signs, guards or old primary gains | 0 |
| Confirmed undos restoring old responses and retaining scores | 32 / 32 |

This is a separate post-freeze coexistence test. Every visit included independent common rotations of the clocks and a hold. The largest tested boundary drift was below $1.6\times10^{-14}$ radians. The maximum score discrepancy was below $1.6\times10^{-15}$. [Per-history record](together.json)

## Evidence and scope

The [original handoff](NGI_09.md) is preserved. Its [pilot](pilot09.mjs) reproduced the [reported numbers](pilot.txt). The [event audit](guard/README.md) found that all 36 first disagreements between the learned NGI 08 writer and the conservative guard were learned writes on substituted packets. Twenty-five passed the output checks anyway. Verification of arrival, permission, output safety and task value remain separate.

The [methods and reproduction notes](decisions.md) include accounting, controls, uncertainty, changed-order failures and costs. The independent navigation replay reproduced 25 files byte for byte. Pilot replay, timing, storage, guard and combined tests were separately repeated.

All work is local under this directory. No changes were made to the native kernel, Lab, earlier evidence, accepted manual, runtime identity, training, Lean or public repository. All results concern controlled numerical experiments.
