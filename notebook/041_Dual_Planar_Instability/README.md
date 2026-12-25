# 041 · Which measurement keeps the seed order?

**Follow-up** · [Seed 5 and the common multiplier](SEED_RELATIONSHIPS.md) · [The four observational tools now in TriOcta Lab](../TriOcta_Lab/DUAL_PLANES.md). This original review predates their implementation.

[Notebook](../START_HERE.md) · [March paper](originals/Geometry_Controlled_Instability_in_a_nonlinear_dual_planar_field_system.pdf) · [Original archive](originals/analysis.zip) · [Equations and checks](checks.md) · [Reproduce the analysis](check.py)

**24 December 2026 · Historical field experiment.** I checked 2,400 exported runs across eight couplings and three angles. The paper and archive match the local copies under record 18973061 byte for byte. The archive contains summary measurements and figures. It supports a new comparison of paired checkpoints. The equations and fields needed for an independent solver replay are incomplete.

## A seed can remain distinguishable after the energy order changes

Take the 100 runs at 45° and α = 0.20. The archive labels every one amplified. Rank the seeds first at time 50, then at time 100, separately for each observable. The spectral peak column keeps 97 ranks exactly. Only seeds 5, 52 and 78 exchange places, all within ranks 4–6. Energy keeps one exact rank.

![Paired ranks for the same 100 trajectories and all eight couplings](seed_order.png)

The result depends on the setting. At α = 0.14, energy keeps 84 exact ranks and the peak keeps one. At α = 0.17 the counts are five and one. Even at α = 0.23, where 83 of 100 runs receive the runaway label, 47 peak ranks survive. A changed rank can still preserve approximate order. The [comparison table](time_pairs.csv) includes Spearman correlations for all five readouts.

### Can one reading identify an earlier run?

I tried a separate test at 45° and α = 0.20. Twenty known pairs calibrate a single multiplier between times 50 and 100. For each of the other 80 final readings, find the closest scaled earlier value among those 80 candidates in log space. Each query stands alone. The test never forces a one-to-one assignment.

| Input precision | Peak matches out of 80 | Energy matches out of 80 | Peak with shuffled pairing |
| --- | ---: | ---: | ---: |
| As exported | 79.19 | 1.14 | 0.97 |
| Four significant digits | 75.94 | 1.14 | 0.98 |
| Three significant digits | 63.50 | 1.16 | 0.99 |

These are averages over 1,000 random splits of the same 100 runs, with fractional credit for ties. The setting stood out during exploration. The test estimates sensitivity to calibration and rounding within this archive. Generalization to fresh runs is open. [Split checks](split_checks.csv) · [Individual ranks](mixed_020_ranks.csv)

This connects to [Seed memory](../039_Exchange_and_Half_Turn/README.md) and [Rhythm](../040_Reciprocal_Maps_and_Toroidal_Flow/README.md). A readout can lose a distinction while another preserves it. Here we can identify a recorded realization. We have no exchange intervention, and a seed-specific initial scale or an unchanged field component could be enough. The data do not establish learned memory, a storage mechanism or information transfer.

## How the geometry changes the result

![Counts and normalized growth over the second half of the experiment](late_gain.png)

At α = 0.17, 91 of 100 aligned runs carry the runaway label. None do at 45° or 90°. At α = 0.23 the three counts are 100, 83 and 0. At 90° there are **300 amplified runs** across the three largest couplings. “No observed runaway through time 100” captures the distinction.

| Angle | Sampled bracket for 50% runaway | Linear interpolation | Interpolation × cos θ |
| --- | --- | ---: | ---: |
| 0° | 0.14–0.17 | 0.15648 | 0.15648 |
| 45° | 0.20–0.23 | 0.21807 | 0.15420 |
| 90° | No crossing through 0.23 | — | — |

The first two projected estimates lie within about 1.5% of each other. That makes α cos θ a useful comparison to try. Only two crossings are available and the scan spacing is 0.03. A new angle or a finer grid is needed to discriminate a cosine law from alternatives. [Crossings](thresholds.csv)

### The orthogonal case offers a control

Across all 800 orthogonal runs, E(100)/α² equals approximately 40,485.7134493. Energy rises through the amplified label without any appreciable change in this coefficient. At the same endpoint the maximum of CTT varies across seeds and retains all 100 ranks across every pair of couplings. Comparing time 50 with 100 at α = 0.02 preserves **zero** exact CTT maximum ranks. Robustness to a parameter change and persistence through time give different answers.

Across all 2,400 runs, the time-50 energy lies within 0.953% of the exported initial energy times 250,000². This motivates the lower chart’s comparison E(100)/[4 E(50)]. A value near one follows this quadratic reference. The [checks](checks.md) explain why a few checkpoints cannot establish a growth law.

## Four tools I would add to the clock

1. **Geometry scan** — Open any of the 24 cells, inspect all 100 seeds and see both the sampled brackets and the interpolated crossings. Toggle α and α cos θ. Leave unsampled angles empty.
2. **Growth comparison** — Compare endpoint labels with E/α² and E(100)/[4 E(50)]. Flag invalid readings and show the effect of excluding them.
3. **Seed matching** — Compare two checkpoints or two couplings. Switch between energy, peak, trace amplitude, CTT maximum and H. Include held-out matching, rounding and shuffled controls. This is my first choice.
4. **Saturation check** — Place the paper’s scalar equation beside a reference curve and a selectable finite threshold. Show the positive equilibrium and why crossing a threshold can coexist with bounded evolution.

These would be independent observations and a scalar reference in the local lab. The angle in this study describes a historical pair of fields. Its relation to the folded shell, the two displayed sizes and the two tetrahedra remains unspecified. The lab, native dynamics and accepted manual remain unchanged.
