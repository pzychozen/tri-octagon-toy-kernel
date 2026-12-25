# Rhythm · Three ways to read a clock

[TriOcta Lab](README.md) · [Research 040](../040_Reciprocal_Maps_and_Toroidal_Flow/README.md) · [Mathematical checks](../040_Reciprocal_Maps_and_Toroidal_Flow/checks.md) · [Verification](VALIDATION.md#rhythm)

Open **Observations → Rhythm**. Harmonics reads a trajectory. Attractors and Phase averaging each have an independent calculation. All three leave the shared TORMENT state, both shells and the run library unchanged.

## Harmonics

![Three markers on the same real bearing](RhythmHarmonics.png)

Leave the defaults at **SIMS · Research 032**, seed 24, **Real projection**. Compare **One update** with **Two updates**. Look at **Final 100 pairs** on the right. The numbers below are medians of the marker change over comparisons ending at samples 1900–1999.

| Lag | Bearing, m = 1 | Triangle, m = 3 | Sixfold, m = 6 | Rosette, m = 12 |
| --- | ---: | ---: | ---: | ---: |
| One update | 0.99999997 | 0.99999973 | 0.00126996 | 0.00253991 |
| Two updates | 0.00027135 | 0.00081404 | 0.00162808 | 0.00325615 |

A white ring shows the marker at the earlier sample. The colored dot shows it now. The score is half the distance between these two points on the unit circle. Opposite points score one. The third harmonic nearly reverses on one update and nearly returns on the next. Both even harmonics would hide an exact half-turn. A stable rosette alone cannot establish persistence of the original direction.

- **Projection & reversal** places the bearing against the two projected tetrahedra. [See the reference frame](RhythmProjection.png). Within SIMS, use **SIMS half-turn** to inspect that step in the original comparison. The first sample has no incoming update and opens the first available pair. The **Harmonics** shortcut returns with the same seed and real or imaginary projection.
- **Angle source** selects either transverse bearing, the recorded clock or the individual phase of A, B or C. The projection uses the real or imaginary parts of Ω on the two axes (1, −1, 0)/√2 and (1, 1, −2)/√6. Lengths ≤ 10⁻¹⁰ of the full complex norm have no bearing. A zero channel has no phase. The instrument leaves gaps and reports how many pairs were usable.
- **Twelve clock ticks** is a fixed sampling example. Full-circle tick angles u give cos(12u) = 1. Using the March coordinate x = u/2 gives cos(12x) = cos(6u), alternating between ±1. The **Recorded clock** choice reads the trajectory’s own sector index and number of sectors.
- **Loaded Observatory run** starts at the displayed sample and reconstructs Ω from recorded magnitudes and phases. SIMS replays the original archived settings with g = 0.6668, ε = 0.0002, λ = 0.001 and Δt = 0.02776. Fingerprint in [SRG instruments](SEED_LAB.md) still averages over the three channel phases.

## Attractors

![Independent reciprocal iterations and their fixed points](RhythmMap.png)

Choose **Two attractors · π and e**. Tap either side of unity on the graph to set the initial value. Play or step forward, then try **Exchange starting values**. The original and partner start at x₀ and 1/x₀. Each applies the printed map independently.

$$
f(x)=\frac{Ax^4+Bx^2+1}{x^4+Bx^2+A}
$$

The dotted diagonal marks f(x) = x. The axes display positive values on a log scale. The product error |xy − 1| measures numerical drift. At A = π, B = e the two attracting fixed points are approximately 0.449577 and 2.224315. Starting exactly at 1 keeps both there even though the fixed point repels nearby starts.

In the selectable domain 1 < A < 5 and B ≥ 0 the pair exists for 3A > B + 5. At equality the slope at unity is one and approach is slow. **Basins of attraction** shows the direction of movement and the two orbits. Arrival means the first iterate within 10⁻⁶ of the predicted limit. A pending result means the selected iteration budget ended first.

From **Flow lab → Reciprocal locks**, choose **Iterate current A, B · +Bx²**. This copies the selected point including its perturbation into the positive-real map. The printed plus convention applies regardless of the sign selected for the earlier scan. The shortcut accepts A from 1.000001 through 4.999999 and B from 0 through 12.

## Phase averaging

![Scalar phase and sector dwell time at the observation cutoff](RhythmPhase.png)

Open this directly or from **Recursive time → Continuous flow → Phase averaging**. The reference equation uses a separate phase φ and curvature κ.

$$
\dot\kappa=A\kappa^p(1+\eta\cos12\varphi),\qquad
\dot\varphi=\gamma\kappa,\qquad p=12/\pi.
$$

One circuit advances φ by π, so the dial shows six petals. The twelve bars accumulate elapsed time in consecutive 15° sectors starting from the initial phase. Equal angular spacing can give unequal dwell times.

1. At the default cutoff t = 20 the solution is finite. Select **Next complete circuit**. The equal-angle mean of cos(12φ) returns to zero up to rounding. The time mean weights each angle by 1/(γκ).
2. Compare **Circuit averages** with [Complete circuits only](RhythmComplete.png). The first includes a pink partial circuit. The second rescales the complete circuits to show small time-weighted differences. Long runs display a window around the cursor. The CSV includes every circuit.
3. Under **Transformed Y**, each full circuit changes Y = κ^(2−p) by exactly −(p−2)Aπ/γ. The residual subtracts the unmodulated line at equal unwrapped phase travel. Cancellation of the cosine leaves this background decrease intact.
4. Choose **Divergence limit**. At the defaults there are 17 complete circuits and a fraction of another before T* ≈ 35.465774. **Early divergence · trial 29** reaches the limit at 19.517499 before finishing one circuit. **Disable modulation** checks the unmodulated formula T₀ = κ₀^(1−p)/(A(p−1)).

The phase timeline uses sample indices. Playback can skip intermediate samples for long traces. The arrows step one sample, and the time cutoff is inserted when reachable. The limit row gives Y = 0 and leaves divergent κ blank. The scalar reference has finite divergence time throughout the offered parameter range. It makes no claim about fluid regularity or the native kernel.

## Saving a comparison

Use **Export trace** for the full numerical history. The second CSV contains window medians, fixed points or the circuit table. **Settings JSON** records the applied controls, sample and view. Save the settings alongside the CSV to distinguish data sources. The URL fragments `#harmonics`, `#attractors` and `#averaging` open the default instruments when appended to the running lab address.

[Implementation](web/rhythm-math.js) · [Numerical tests](tests/rhythm_checks.mjs) · [Browser checks](tests/browser.mjs)
