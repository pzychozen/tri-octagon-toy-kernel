# SIMS in TriOcta Lab

[Start Lab](Start%20Lab.cmd) · [Research notebook 032](../032_Plasticity_and_Stability/README.md) · [Source checks](../032_Plasticity_and_Stability/checks.md) · [Verification](VALIDATION.md)

**What keeps moving after a velocity window closes?** Open **SIMS** and choose **24 · Alternating power**. At the last two samples, channel 1 falls from 89.30% to 0.06% of the total. Switch to **Optics** and step back once. Face A at x = 1 changes by roughly 0.01 percentage points. The two faces at x = 1.5 move together from 7.94% to 67.46%. Their signed difference stays at zero to numerical precision. The common power carries the change.

![Seed 24 in the optical comparison](SIMS_Optics.png)

## Three ways into the same history

- **24 · Alternating power** opens the final 15 samples. Select **Velocity → Last hit** to inspect #1006. One step later, v falls from 1.38954 to 0.66767. The phase contribution falls sharply. The Z step changes by less than 0.0002.
- **308 · Z keeps v high** opens #1999 at ε = 0.0005, g = 0.6670. The phase step is only 0.00210 radians. A Z step of 0.66073 and a corridor contribution of 0.5 already give a velocity above 0.8.
- **1 · Z before Ω** opens #1809 at ε = 0.0002, g = 0.6670. Jump to the listed exits. With the initial observation rule, a low-coherence spell is confirmed at #1792. Z radius becomes nonfinite at #1810 and Ω at #1811. Across 7,600 distinct replays, the radius exits earlier than Ω in 5,005. An overflow in the squared radius can occur while the channels are still finite.

The examples use the reference grid and θ = 0.8. They preserve your coherence rule. **Copy to Observatory** fills the form and leaves the displayed trajectory alone until you press **Run model**. The two shell sizes still share one Ω.

## 1. Ensemble

![The archived zoom grid with first exits from replay](SIMS.png)

Set ε, pick a column for g, then choose a seed from the menu or click a point. Horizontal jitter separates coincident dots. The discrete columns are equally spaced, including on custom grids. The line is the median and the ribbon gives the 10th and 90th percentiles with linear interpolation. The selector switches between last-hit time and the fraction of finite Z radii over the whole run.

The **upper plot** covers the full record. A last hit is the final finite transition with v ≥ θ, indexed by its ending sample j. The plotted time is j × dt. Zero encodes no hit. For the color categories, no hit takes precedence, then numerical exit, then a hit at the final sample or an earlier hit. A final hit leaves the window open. Earlier misses are possible before the last hit.

The **lower plot** shows the fraction still observed through each sample. The slider sets the horizon h used by the right-hand counts and grid boundary. Select finite Z radius, finite Ω or joint survival. A seed meets the criterion when its first relevant exit is strictly after h. For the chosen maximum loss α, the reported g is the largest tested value with at most floor(α × seed count) failures. Gaps and nonmonotone behavior remain possible.

The interactive estimate uses 500 deterministic bootstrap draws with replacement, each reusing the same drawn seed IDs across every g. The displayed 10–90% range uses the lower and upper bounding order statistics among draws that admit a boundary. **No bound** counts draws without a qualifying grid point. The [earlier study](../032_Plasticity_and_Stability/finite_grid_resampling.csv) used 5,000 draws and several seed counts. These are finite-grid estimates conditional on the observation rule and horizon.

## 2. Velocity

[Velocity example](SIMS_Velocity.png) · [Original velocity function](v40/definitions.py)

The displayed components enter in quadrature. The corridor contribution is 0.5 times the indicator of a corridor change. The phase step is the absolute wrapped argument of the complex overlap of adjacent Ω states. The Z contribution is the Euclidean distance between consecutive Z_total values. The κ weight is zero. The upper chart clips values above 4 for visibility. The values panel and CSV preserve finite values at full range.

The lower chart shows third-harmonic coherence and center power C = |ΣΩ|² / (3 Σ|Ω|²). The ½ line helps inspect the graph-only reflection near g = ⅔. Seed 308 illustrates the limit of that comparison in the full model.

## 3. Alternation

[Channel comparison](SIMS_Alternation.png)

For channel shares pᵢ = |Ωᵢ|² / Σ|Ω|², the lag-L change is ½ Σ|pᵢ(j) − pᵢ(j−L)|. The two lags use L = 1 and 2. The panel reports finite medians in the last 100 sample positions through the cursor, shortened at the beginning. High one-step variation with low two-step variation supports alternation in that interval. Stationary shares also have low two-step variation. The display alone cannot prove a limiting cycle.

## 4. Optics

The [existing dual tetrahedron observer](OBSERVATIONS.md) reads normalized complex amplitudes at y = 0. Both x positions are computed from the same sample. Select individual legend entries to separate overlapping lines. The bottom plot shows A − B and (A + B)/2 for both positions. At 550 nm the x = 1.5 phase signs are (+, −, −) on both faces. The residual compares the actual change in their mean with −⅔ times the change in channel 1 share, the graph-only reflection prediction. Broadband Y uses the existing illuminant and color weighting. The 550 nm cancellation need not persist there.

## 5. Coherence

[Coherence and numerical exits](SIMS_Coherence.png)

A phase observation requires three finite, nonzero channels. For these samples |S| = |mean exp(3i arg Ω)|. The initial lab rule asks for **eight consecutive samples strictly below 0.5**. Adjust both values. Confirmation occurs on the last sample of the first qualifying spell. Initial counts first spells beginning at zero. Later counts first spells beginning after zero. At ε = 0.0002 and g = 0.6668, 115 of 400 seeds start with such a spell and 26 first qualify later. The remaining 259 have no confirmed spell within the 2,000 samples. The rule is a proposed observer. Confirmation can be followed by recovery.

Phase censoring occurs if a phase becomes undefined before confirmation. At each sample the fractions with confirmed loss, prior censoring and an intact observed record sum to one. The Z exit curve is independent. Joint survival requires an intact observed record, finite Ω and finite radius throughout. The coherence tab keeps the group chart at full span as the upper chart zooms into the selected seed.

## Source and export conventions

The [three supplied tables](data/sims/) contain 8,400 rows. Zoom has 400 seeds at eight couplings per ε. Focus has 200 at five couplings per ε. The 800 duplicates agree exactly. For every distinct replay the lab checked both last-hit times, both hit counts, finite radius count and late velocity median. The archived tables provide summaries. The first exits and per-sample observations come from deterministic TORMENT replays.

The reference uses UI normalization, theta_scaled, λ = 0.001, 2,000 samples and dt = 0.02776. The historical mapper passed 0.1 as a selector mode, leaving the third coefficient unscaled. The equivalent explicit multiplier in the Observatory and new sweeps is **1**. The [settings comparison](../032_Plasticity_and_Stability/checks.md) documents the distinction.

**New ensemble** opens a paired sweep over lists of ε and g and an inclusive seed interval. The default [18-history example](runs/20261224-103930-1e691a/summary.csv) is saved in Run library. The earlier Plasticity window and six-ray Survival & event grid remain available separately. A new ensemble stores the summary, settings and all coherence samples. The detailed seed view reruns that seed and checks the discrete results against the stored record before displaying it.

**CSV ↓** in Ensemble exports the selected ε grid, observation rule, boundary and each seed’s indices. In any seed view it exports the entire trace, including both optical bands. Indices begin at zero. Exit index equal to the step count means no observed event before the record ends. Check phase_exit before interpreting an unconfirmed coherence_exit. Undefined values are blank. Column suffixes 1 and 15 denote x = 1 and 1.5. A Y prefix denotes broadband luminance.
