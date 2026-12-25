# 032 · Measurements and controls

[Review](README.md) · [Velocity paper and Figure 1](new_stability_class-1.pdf#page=6) · [Coupling table](coupling_summary.csv) · [Resampling](finite_grid_resampling.csv)

## Source identity

The 8 files specific to SIMS match the [local SIMS archive](../../../pdfs_old/SIMS/) byte for byte after removing the download suffixes. The [mapper](<plasticity_map(1).py>) also matches [the lab copy](../TriOcta_Lab/v40/plasticity_map.py). The two variant scripts match the water files in [031](../031_Emergent_Z_and_Recursive_Water/README.md) exactly. Neither water script generates this sweep.

The [focus table](<plasticity_focus(1).csv>) covers 200 seeds, five couplings and two ε values. Each [ε = 0.0002](<plasticity_zoom_eps0002(1).csv>) and [ε = 0.0005](<plasticity_zoom_eps0005(1).csv>) zoom covers seeds 0–399 at eight couplings from 0.6668 through 0.6675. All 800 overlapping rows at g = 0.6670 and 0.6675 agree in all fields. We use the zoom rows there and keep the remaining focus rows. Each archived trajectory has 2,000 samples, 1,999 transitions, dt = 0.02776, Z_total and no κ weight.

Section 2.8 and Figure 1 use the [first velocity panel](<t_last08_band_eps0p0002(1).png>), [second velocity panel](<t_last08_band_eps0p0005(1).png>) and [radius-finiteness panel](<z_finite_frac_band_eps0p0002(1).png>). The coupling table reports linear-interpolation quantiles over seeds. For example, at ε = 0.0002, g = 0.6671 the 10th percentile, median and 90th percentile for the 0.8 threshold are 40.196, 45.166 and 55.492 rounded. The median finite fraction is 0.8155. The flat upper band at 55.49224 is the last available transition.

## What the summaries establish

Define m = round(2,000 f_Z), the count of finite radii, and jθ = round(t_last / dt). Zero means no threshold hit. A hit at transition j uses states j−1 and j. A full record can end above threshold without showing when activity will eventually end.

- Among 6,400 zoom records, 4,754 have incomplete radius coverage. In every one j₀.₈ = j₀.₉ = m−1. The same identity holds in all 5,154 incomplete records among 7,600 distinct inputs. A count becomes a last finite index only for a contiguous finite prefix. The summary alone cannot certify this condition.
- Of 1,646 fully finite zoom records, 1,382 have a 0.8 hit on the last transition. Another 255 have an earlier positive last hit and 9 never reach the threshold. Across the zoom, 147 last-hit times change between the two thresholds. All of those rows have full radius coverage.
- In 2,058 zoom rows the number of 0.8 hits is less than j₀.₈. This guarantees at least one prior miss. A first exit, a last active transition and the first non-finite state answer different questions. The radius calculation can overflow while individual coordinates are finite.
- [Paper p. 5](new_stability_class-1.pdf#page=5) defines a coherence region and separate exit times. Establishing their order requires an explicit criterion for each, both events on one timeline, and an indicator for records ending before an event. Calling an early last hit a coherence exit would build the conclusion into the measurement.

## Seed resampling

I used full radius coverage as a proxy only. Within each ε I resampled whole seed profiles across all eight g values with replacement, using NumPy default_rng(24), 5,000 draws for each size 25, 100, 200, 400 in that order. The reported grid bound is the largest sampled g with at least 1−α of drawn seeds fully finite. “None” records an empty eligible set. The two tolerances are explicit analysis choices.

At 400 seeds and α = 0.05 all 5,000 draws returned 0.6669 at ε = 0.0002. At ε = 0.0005 none of the eight g values qualified in any of these draws. At α = 0.50 the first grid returned 0.6670 in 4,998 draws and 0.6669 twice. The second returned 0.6668 in all 5,000. Thus the grids give a repeatable finite-horizon transition estimate with a specified statistic. The median can conceal large variation. At ε = 0.0005, g = 0.6668 the median f_Z equals one while 162 of 400 records have partial coverage.

## Replaying the historical inputs

The local mapper calls default_k_triplet(float(k3_scale)). In the [available selector](../TriOcta_Lab/v40/constants_selector.py) that positional argument selects a mode. A float falls through to the theta-scaled triplet, approximately (1, 1.22089647, 6.35310346). The CSV label 0.1 never multiplies k₃ here. The [Observatory](../TriOcta_Lab/experiment.py) explicitly multiplies the third entry. The [core default](../TriOcta_Lab/kernel_torment/params.py) phase coupling is 0.001. Use these equivalent settings in the Observatory for the demonstration.

| Control | Value |
| --- | --- |
| Seed, g, ε | 24, 0.6668, 0.0002 |
| Phase λ, steps, time step | 0.001, 2,000, 0.02776 |
| Initial Ω, triplet, k₃ scale | ui, theta_scaled, **1** |
| Velocity | Z_total, wκ = 0 |
| Noise | Both zero |

For seed 24, the resulting Ω and Z_total arrays matched the historical mapper replay exactly. Changing only the Observatory scale to 0.1 moved the last 0.8 hit from 1,006 to 1,999. The matching replay establishes a way to recover these records with this local version. The CSV alone cannot identify every dependency originally used.

## Readout geometry

The [accepted research route](../../../research_reference/TRIOCTAGON_RESEARCH_MANUAL_01_R2/accepted/candidate_atlas/QUESTION_TO_SOURCE_ROUTER.md) distinguishes the native update, its observations and the proved alternating branch. [Atlas entry 01, item 4](../../../wt-swct-pub01/research/mathematical_atlas/entry_01_complex_triad/TRIOCTAGON_ATLAS_01_CLOSEOUT_v0.1.md) gives the graph decomposition. [Paper G](../../../wt-swct-pub01/papers/PAPER_G/v0.1.1/source/paper_g.tex) uses its own parameter family. The following finite-record comparison provides no identification with its certified cycle.

Let Ω = w1 + ζ where w is the complex channel mean, Σζⱼ = 0, K = Σ|Ωⱼ|². The stored center power is C = 3|w|²/K. The graph step alone sends ζ to (1−3g)ζ. Its overlap with the input, divided by K, is

    C + (1−3g)(1−C) = 1−3g(1−C).

It changes sign at C = 1−1/(3g), about 0.500100 at g = 0.6668. At g = 2/3 the graph step is the reflection w1−ζ and the overlap is 2C−1. The full step includes the nonlinear onsite term and simultaneous phase adjustment. An overlap near zero has a sensitive argument. The [velocity function](../TriOcta_Lab/v40/definitions.py) uses the magnitude of this argument on the actual consecutive states. With the recorded settings the corridor changes every step, giving

    v_rec² = ‖ΔZ_total‖² + |arg(Σ Ω′ⱼ conjugate(Ωⱼ))|² + 0.25.

This explains why a small phase increment can yield a velocity near 0.5 even while intensities alternate. On the reflection alone, all three Fourier powers at the [lab marker](../TriOcta_Lab/OBSERVATIONS.md) stay fixed. At x = 1.5, y = 0 and 550 nm the two face amplitudes use the same signs (+,−,−). Their common power is |2Ω₁−ΣΩⱼ|²/(3K). Writing p₁ = |Ω₁|²/K, expansion under ζ → −ζ gives

    Δp₁ = −4 Re(conjugate(w)ζ₁)/K
    ΔI₁.₅ = 8 Re(conjugate(w)ζ₁)/(3K) = −(2/3)Δp₁.

In the actual 400 trajectories the largest absolute residual |ΔI₁.₅ + (2/3)Δp₁| across all 799,600 transitions was 0.001338 or less. The detector is intrinsically insensitive to a change confined to the other two channels if p₁ stays fixed under this reflection. Cycling the channel labels gives complementary tests. This is a model of the existing 550 nm readout, with no inference about a material optical system.

## Files and indexing

[Seed 24](seed24_probe.csv) and [seed 62](seed62_probe.csv) use zero-based stored state indices. v and its components describe the transition ending at that row. A and B denote marker powers at x = 1. Columns with numeric suffixes identify the detector position. Y denotes broadband luminance. The water sign uses the three unit phases, while optics uses the recorded complex amplitudes.

The [400-seed table](matched_replay_06668.csv) records last-hit indices and counts, phase-only |S|, the water test and intensity-share changes. The final 100 states are samples 1900–1999. Transition summaries use 100 differences ending at those same samples. tv_lag1 and tv_lag2 are medians of half the sum of absolute changes in the three normalized channel intensities at lags one and two. The optical versions use center, A and B powers at x = 1. A small two-step change can accompany a stationary state, so compare both lags. first_below08 uses 2,000 for no observed miss.

The [center comparison](center_and_activity_06668.csv) and [neighbor checks](neighboring_cells.csv) use the pre-transition center for active and quiet counts and the last saved center for the endpoint comparison. The approximation based on C < 0.5 is diagnostic. It leaves out the shift of the exact graph threshold and the full nonlinear and phase terms. The residual column compares each actual update with the exact g = 2/3 graph reflection, relative to input norm. Detector-step summaries are medians of absolute changes over the final 100 transitions. All replay checks used Command Prompt with the torment environment. No app settings or saved trajectories were changed.
