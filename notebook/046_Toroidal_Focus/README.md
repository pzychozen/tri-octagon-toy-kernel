# 046 · Can three directions meet at one focus?

Open **Torus focus** in TriOcta Lab, or run [Start Focus.cmd](../TriOcta_Lab/Start%20Focus.cmd). Select **Your sketch** for the axial section, then **Waist** to see where six tracers on three bearings finish. Change the waist strength, click the map or try **Ring of foci** and **Twin foci**. The Observatory and the native TORMENT evolution are unchanged.

![Two opposed cones with orange end rings, a green waist and a size versus strength scan](TorusFocus.png)

## What was recovered

The [October cone note](https://github.com/pzychozen/trioctagon-physics/blob/main/papers/COHERENCE_RETURNS_AND_PHASE_REMAINDER_BOUNDS/NEXT_DIRECTIONS_2026-10-31.md#L31) explicitly set the tight central toroid aside. The old diagrams and new sketch motivate a three-ring section. There is no unique pressure law or set of dimensions in the note.

I used upper and lower rings sharing an axis with a smaller ring at the middle. Three generators 120° apart per cone approach a finite core from opposite sides. Each end rim touches its tube at its inner equator. The upper and lower crowns bound an axial extent. They do not impose hard reflecting walls. **Sketch only** removes the field. Even in [45° double contact](../TriOcta_Lab/FOCUS_FIT.md) the central hole has radius 0.04953 in units of the panel width.

## What the added field does

Each ring contributes a softened inverse-square potential averaged around its circle. Probes follow the downhill direction without inertia. The waist can restore sideways displacement while pushing away from the midplane. The two ends can do the opposite. Both restoring slopes have to be positive at a balanced center.

| Relative waist strength at default radii | Observation |
|---|---|
| 0 | The default launch escapes sideways |
| 0.00175 | Finite-radius endpoints around the axis |
| 0.004 | All six tracers reach the same small core |
| 0.00458022 | The two local curvatures agree |
| 0.008 | Endpoints separate above and below the waist |

The strict positive interval is approximately **0.001950884 to 0.006934833**. It is a local test. On the [7,081-cell grid](map.csv), 1,248 cells passed that test and 1,157 reached the core at time 0.8. Of these sets, 104 passed only the local test and 13 only the endpoint test. At the defaults a launch at 0.13 escapes. A change to an inverse-distance potential also loses the positive-curvature result. See [field and independent quadrature](../TriOcta_Lab/FOCUS_FIELD.md).

**Resizing separates central stiffness from reach.** Scale both waist dimensions by k and strength by k⁴. The central curvatures remain identical. At k = 0.5, 1 and 2 the last sampled successful distances were 0.045, 0.091 and 0.183 on a 45° ray, with 0.001 spacing. The k = 2 row is a field-only comparison because the waist exceeds the panel distance. See [seven scales](scales.csv). These distances are finite-time samples with a fixed core tolerance.

## The magnetic comparison

![Drive reversal and spatial field mismatch](Opposed.png)

**Try +10% and Swap ends.** The relative product stays 0.99. The force at the center changes from −1.789 to +1.789. For matched reflected launches the final heights are −0.04514 and +0.04514. Both miss the 0.012 core. Equalizing both ends at √0.99 preserves the product, cancels the bias and returns the probes to the core. On the 257-point test ball the RMS mismatch to the original unmodulated vector field drops from 1.79227 to 0.00668.

This uses two ideas from H. F. Halldórsson's *Adaptive Magneto-Field Coupling and Spatial Resonance Control* (July 2025), sections 6–10. The local manuscript and original data stay outside this distribution.

* With fixed spatial templates and opposite modulation, the normalized integrated dot product is (1+x)(1−x) = 1−x² for nonzero baseline. For x = a sin θ, a continuous cycle gives mean 1−a²/2 and variance a⁴/8. With baseline 0.01 the nine historical amplitude-sweep means agree within 0.070% relative error. Their variances are 0.58–4.28% above that ideal prediction. The recorded mean falls as amplitude rises.
* The 300-row historical adaptive trace ends at 0.99625 rad and amplitude 0.29383. That file alone cannot substantiate convergence to π and 0.12. Different controllers or runs may have been used.
* The spatial objective compares a vector field to a target. Here the target is the default equal-end field at the current dimensions with the same central torus. The end-drive substitution and matched-product adjustment are new mathematical controls. The force is the toy gradient, with no physical magnetic units. These tests establish neither experimental confinement nor gravity modulation.

The [51 drive settings](opposed.csv) use frozen snapshots. Their cycle variance and force RMS use 256 phase samples per amplitude. The two paths are mirror images including the launch sign. The matched-product comparison rescales time along with the normalized strengths. There is no assumption that a moving field reaches static equilibrium within a cycle.

## Can direction alone bring the center back?

**Recenter at fixed coupling** adapts section 10 to one signed reading. The historical center-focused plot shows amplitude fixed near 0.30 and mean spatial error fluctuating near 1.345 × 10⁸, with no clear convergence. The following controller is a new experiment using the toy pressure law.

Write the upper and lower strengths as m exp(u) and m exp(−u), where m = √(1−x²) and u initially equals atanh(x). Their product stays m². At the origin the signed force is

    Fz = −4 H m sinh(u) / (R² + a² + H²)².

The controller uses the sign of Fz, with a stop at zero. It multiplies the two drives by reciprocal factors. Equivalently, step i adds sign(Fz) × L/2ⁱ to u, with L = atanh(0.25) and i starting at 1. If |u| ≤ L/2ⁱ⁻¹ before the update, the sign points toward zero and |u| ≤ L/2ⁱ afterwards. The actuator setting stays in [−L,L]. With ideal sensing, every allowed initial imbalance therefore ends within L/4096 after twelve steps. This bounds the actuator setting. Capture is a separate numerical test.

| Controller at default geometry | All six inside the core, out of 101 |
|---|---:|
| Hold initial drives | 9 |
| Twelve direction readings, halving step | 101 |
| First reading reversed | 9 |
| Ignore force magnitudes below 0.5 | 77 |
| Always move the wrong way | 1 |
| Fixed step L/2 | 17 |
| Directly set both strengths to m | 101 |

[All 707 cases](feedback.csv) cover x from −0.25 to +0.25 every 0.005. Feedback happens before launch. The field then stays fixed until τ = 0.8. Three equivalent bearings per side allow two paths by symmetry. The maximum ideal-feedback final distance was below 0.000039. A wrong early reading matters because the subsequent steps together are shorter than the first. In the Lab select **+10%**, then **First reading reversed**. Direct equalization assumes access to the correct target amplitudes and is the simpler control when that information is available.

## What the recorded run measures

The three plotted Dominance lines are two alignments and their difference. To test three actual channels, use the complex amplitudes Ω. The [common-mode fraction](../TriOcta_Lab/FOCUS_RUN.md) is 99.9859% at seed 24 sample 554 and 62.5670% at 1063, despite tighter phase alignment at the latter. This is a passive readout. No mechanism transferring that fraction into spatial pressure has been assumed.

[Summary](report.json) · [Controls](probes.csv) · [Launch test](launch.csv) · [End boundary](boundary.csv) · [Fold and clearances](../TriOcta_Lab/FOCUS_FIT.md)

Run these checks from TriOcta_Lab using Node 24. The study check also reads the bundled seed 24 run.

~~~cmd
conda activate torment
node tests/focus-fit.mjs
node tests/focus-run.mjs
node tests/focus-quadrature.mjs
node tests/focus-study.mjs --check
node tests/focus-opposed.mjs
node tests/focus-feedback.mjs
~~~
