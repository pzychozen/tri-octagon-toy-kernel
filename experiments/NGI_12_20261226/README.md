# NGI 12 · The 37-point clock

[Open the spinning clock](ThirtySeven.html) · [Equations, controls and reproduction](methods.md) · [Earlier 216 construction](../NGI_11_20261226/counts/README.md)

**The clock can learn to spend longer in a useful configuration.** In 512 simulated preparations a selected pair stayed open for **24.96%** of a revolution after adjustment, up from **13.96%**. The total turn period and time-averaged inner width stayed fixed. Two other pairs lost time. The 216 label alone gave no advantage over the complementary 108 for predicting which cross-shell pair was open.

## Try the comparison

1. In **All 666 pairs**, press **Show pair**. The glowing segment connects outer vertex 3 and inner vertex 1. The horizontal strips show when the same inner vertex can reach three different outer seam tips. Each strip spans the same amount of time.
2. Compare **Uniform**, **Time only**, **Size only** and **Equal budget**. Watch the angular width and share of the turn separately. **Reverse size** applies the learned resize adjustment in the opposite direction. Select **The 216** to see only open links between different seam groups alongside the featured pair.
3. In **Nearest partners**, compare **Learn O3**, **Ask O10** and **Relearn O10**. The second request inherits a speed pattern that favors the earlier one. The two other strips show where the time goes.
4. **Shared turn** restores the historical relationship between the two shells. Their relative geometry stays fixed. The original cube arc gate belongs to a different measurement.

The replay starts at preparation 1 of 512. It uses that preparation’s recorded coefficients, so the percentages differ slightly from the averages below. Drag to orbit, scrub the timeline, change viewing direction or switch preparations. The inner and outer surfaces are folded octagons. Glowing lines represent geometric eligibility only.

## What moves and what opens

In [the historical Lab](historical/README.md) both shells turn together. The cube turns relative to them. At a fixed size ratio every pair length follows the same overall width multiplier. Under the calibrated resizing conditions, two successive readings of two distances forecast all 192 binary arc transitions in 14,400 steps. Two distances selected from the 108 gave the same result as two from the 216. With stationary widths, the arc gate still opened despite all 666 lengths remaining constant.

**The new experiment lets the shells turn independently.** At a fixed inner ratio of 0.84, the first contact with a finite outer panel occurs after just 6.5296°. Continuing at that size would violate the chosen containment condition. Instead, use the maximum size allowed by the three panel planes times a clearance factor. Starting at 0.84 the inner shell shrinks to 0.42 at 60° and returns to 0.84 at 120°. Each labeled vertex then occupies the next sector. [Derivation and finite-panel checks](clearance/README.md)

The original mesh supplies 42 physical panel edges across both shells. The 666 comparisons require an extra rule before the word *open* has mathematical meaning. I tested two rules without a fitted sensing radius.

| Observation at starting ratio 0.84 | Open sometime among 216 | Open sometime among 108 | Time open per pair in either group |
|---|---:|---:|---:|
| Each vertex is a nearest partner of the other across shells | 60 | 30 | 4.558% |
| No third site in the closed ball with the link as diameter | 84 | 42 | 8.692% |

The [second rule](diameter/README.md) considers all 666 pairs, including same-shell pairs and the center. **147 switch, 51 stay open and 468 remain blocked** during the baseline turn. One striking asymmetry survives. All 36 same-half combinations of outer seam tip and inner rim corner open at some point. Exchanging those roles gives 0 of 36. The test is undirected, but the two layers have different geometry.

## What the 216 actually predicts

A 120° turn permutes the three inner seam groups. In a full turn at uniform speed, each same-group candidate has two different-group cousins with identical opening durations shifted by 120° and 240°. The count ratio of two to one follows from this symmetry. It cannot establish a preferred network or explain the BV19 probe counts.

The *ordered* relationship becomes useful once the angle is known. The following are reductions in mean squared probability error against a constant prediction on 1,440 new poses, using the nearest rule. These are deterministic forecasts over a designed angle sweep.

| Information available | Forecast improvement |
|---|---:|
| Membership in the 216 alone | 0.00% |
| Relative angle in 10° bins | 0.13% |
| Angle and membership in the 216 | 3.93% |
| Angle and which way the seam groups differ | 7.73% |
| Matching original vertex heights alone | 12.40% |
| Height match, angle and ordered seam offset | **40.22%** |

Three measured lengths from inner 0 to outer 0, 3 and 10 also recover the relative angle directly. With a known signed 10° advance, the formula predicted the complete next set at **1,440/1,440** poses, including 7,200 pair changes. Reversing the advance missed every actual change. Noise and swapped labels also degraded performance. [Forecast scores](forecast.csv) · [Probe controls](probes.csv)

## Learning to give a pair more time

The learner receives its current shaft phase and a noisy success bit. It receives no target angle, pair ID or prescribed window. During training the evaluator rewards availability of a particular pair. Two learned coefficients adjust rotational speed. I then tested a separate rule that uses the same preference to adjust the scale envelope.

For **O3 ↔ I1**, the empty-ball experiment used a midpoint factor of 0.885 to allow changes in either direction within 0.78–0.99. Values are means across 512 random mounting offsets.

| Rule | Angle open | Time open | Change in mean width over time |
|---|---:|---:|---:|
| Uniform reference | 50.27° | 13.96% | 0% |
| Learned timing | 50.27° | 24.01% | 0% |
| Resizing alone | 55.51° | 15.42% | 0% |
| Reversed resizing | 45.93° | 12.76% | 0% |
| Timing and resizing | 55.51° | 26.44% | +4.41% |
| **Timing and resizing with equal mean width** | **52.32°** | **24.96%** | **0%** |

The equal-width rule improved the selected pair in 512/512 preparations. Its other two partners fell to 8.41% and 8.59%. Timing alone accounts for most of the gain. The difference between 24.01% and 24.96% is the additional benefit of the equal-width resizing rule. The comparison does not equalize mechanical work or acceleration. [Summary](resize_summary.csv) · [All preparations](resize.csv)

For **O3 ↔ I0**, the nearest rule gave 21.65% at uniform speed and 36.62% after learning. The requested pair then changed to **O10 ↔ I0**. Holding the old rhythm gave this new pair just 14.18%. Another 24 turns restored it to 36.61%. All 90 accessible nearest pairs improved on average when trained individually. Phase-independent feedback left the mean near baseline. No amount of timing opened a geometrically excluded pair. [Learning records](learning_summary.csv) · [Each target](all_targets.csv)

## Back to the six original openings

A single once-per-turn timing preference has **exactly zero effect** on the aggregate time of a gate repeating every 60°. Its positive and negative contributions cancel. I let the learner choose among nine angular frequencies using feedback from the original arc rule.

| Inner ratio | Chose six | Uniform speed | Learned frequency and timing | Original Lab easing |
|---|---:|---:|---:|---:|
| 0.78 | 55/512 | 0% | 0% | 0% |
| 0.84 | 424/512 | 5.73% | 8.97% | 33.27% |
| 0.90 | 512/512 | 41.96% | 64.95% | 68.54% |
| 0.99 | 50/512 | 100% | 100% | 100% |

The existing easing rule still performed better. It deliberately slows to zero instantaneous speed at handoff. The learned family has bounded speed and does not know the mounting phase. At the two saturated settings there is no informative opening rhythm to discover. [Results](six_summary.csv)

**Scope.** These tests add an observer, prescribed movement and a feedback controller. No signal was transmitted along a vertex pair. Neither intelligence nor retention nor an intrinsic preference for 216 links follows. The accepted reference, previous research, native kernel, scientific Lab and public repository are unchanged.
