# Does the 216 predict the existing Lab gate?

**Two consecutive readings of two distances predicted every next gate opening and closure in the calibrated spin test.** Two pairs drawn from the other 108 inter-shell relationships performed equally well. The useful signal here is the change in overall size. The historical playback gives the 216 no special role as predictors.

[Source mesh](../../../notebook/043_Monster_Cube/geometry.json) · [Lab motion](../../../notebook/TriOcta_Lab/web/cube.js#L137) · [Layer sizes](../../../notebook/TriOcta_Lab/web/cube-math.js#L61) · [Panel rendering](../../../notebook/TriOcta_Lab/web/cube-plots.js#L36) · [Arc detector](../../../notebook/TriOcta_Lab/web/inner-gate.js#L13)

## Why the distances behave alike

In the original **Spin & resize** view, the counter-turn is between the cube assembly and the shell assembly. Both shells share one rotation R. Write θ for the relative cube turn and α for its distance to the nearest multiple of 60°, between 0° and 30°. At inner ratio s the 37 positions are

    outer w R vᵢ        inner s w R vᵢ        center 0
    w = cos(α)^f        f = 0, 1/2 or 1.

Thus any of the 666 nonzero pair lengths, divided by its length at unit width and the same s, reads w. At a fixed s the full history of length vectors has rank one. Divide by the instantaneous width instead and every normalized length is constant. This statement concerns 3D lengths. Projected distances, directed vectors in a registered frame and independent relative shell turns are different observations.

With known s and positive f, α follows from acos(w^(1/f)). The largest support in the [043 derivation](../../../notebook/043_Monster_Cube/inner_gate/README.md) yields the binary crossing rule

    t = (1 − √3 tan α)/2
    open when (s(1 − t + √2 √(1+t²)) − 2)/(4√3) > 10⁻¹².

This is the inner cube's arc crossing of a finite outer panel. No new contact between shell vertices is implied.

## Recovering an unknown inner ratio

The labels O and I mark outer and inner vertices. Measure A = distance(O0,I3) and B = distance(O0,I4). Both belong to the 216. For a control measure A = distance(O0,I0) and B = distance(O0,I7). Both belong to the complementary 108. Let R² be the squared norm of unit vertex 0 and h twice its absolute height. In either pair of readings the second inner point reverses height. The first pair spans a horizontal distance of one on the unit mesh, the control spans zero. With k equal to 1 or 0 respectively,

    u = (B² − A²)/h² = s w²
    d = √((A² − k u)/R²) = (1 − s)w
    w = (√(d² + 4u) + d)/2
    s = u/w².

Absolute lengths are in units of the initial outer width. This algebra uses the known vertex labels and the historical alignment. As s approaches 1, subtraction to recover d² is sensitive to measurement noise. No instrument noise was introduced.

## Current and future readings

The [test](gate_check.mjs) imports the Lab's sizes, timing, and direct finite-panel gate. It checks positions over 360 phase steps per revolution, offset by 0.375°, in both directions. It uses uniform and eased timing, scales 0.78, 0.84, 0.90, 0.97 and 0.99, and all three resize shares. The meshes at each step include the common counter-turn. For timing the test assumes one degree of playback phase per sample. These 21,600 samples are deterministic and interdependent.

For f > 0 the test recovers the current folded angle from distances. It inverts the easing function if applicable. Given current folded phase p, the two candidates for previous and next folded phase are fold(p−1°) and fold(p+1°). The previous measurement identifies which one came first. Apply the timing law again to the other candidate, then evaluate the analytic support at that angle. Compare with the actual next Lab gate. Each turn is cyclic, including the observation before sample zero.

| Test for nonzero resize share | Different seam groups | Control |
|---|---:|---:|
| Current state from each calibrated length, known s | 0 errors in 3,110,400 | 0 in 6,480,000 across all remaining 450 |
| Current state from two lengths, unknown s | 14,400/14,400 | 14,400/14,400 |
| One step ahead using two successive measurements | 14,400/14,400 | 14,400/14,400 |
| Changes correctly anticipated | 192/192 | 192/192 |

Repeating the last binary state missed all 192 changes. These forecasts assume a known resize share, timing law and constant phase cadence. They test deterministic reconstruction and do not establish an ability to anticipate unexpected commands.

## Where the inference fails

* At s = 0.84, angles 28.5° and 31.5° have identical distances. The active flags on panel 0 are 2 and 14 respectively. One degree later the first has both flags, the second none. A single snapshot fails even with exact arithmetic. Reflecting the entire trajectory also preserves every length and reverses the spin direction.
* At f = 0 the cubes resize alone. Even the full distance history is constant. At s = 0.84 the gate nevertheless opens on 24 of 360 uniform samples, or 120 with easing. Changing the timing alone changes how long the gate stays open.
* With unknown f, width 0.9306048591 at s = 0.84 is consistent with 30° and f = 1/2 (open) or 21.47070143° and f = 1 (closed).
* Transporting the same length threshold calibrated for s = 0.84 and f = 1/2 gave 24 false opens at s = 0.78, 126 missed opens at s = 0.90, or 96 false opens at s = 0.84 and f = 1 per uniform turn. The scale and resize rules matter.

[All scans](scans.csv) · [Numerical checks and counterexamples](results.json)

To verify without modifying evidence, run in a Conda-enabled Command Prompt from this directory.

~~~cmd
conda activate torment
node gate_check.mjs
~~~

The optional --save flag regenerates the two local data files. This observer reads the Lab's geometry and leaves its files and kernel unchanged.
