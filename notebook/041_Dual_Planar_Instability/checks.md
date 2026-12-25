# 041 · Equations, audit and interpretation

[Review](README.md) · [Source hashes](sources.csv) · [Archived rows](analysis/summary_per_run.csv) · [Cell statistics](cells.csv) · [Pair comparisons](coupling_pairs.csv)

## What can be reproduced

The [paper](originals/Geometry_Controlled_Instability_in_a_nonlinear_dual_planar_field_system.pdf) is dated 12 March 2026. Sections 2 and 4 report a periodic Fourier calculation with N = 4096, initial spectral center 32, step 0.0002 and horizon 100. Section 6 gives eight α values from 0.02 to 0.23 in increments of 0.03 and θ in {0, π/4, π/2}. The [archive](originals/analysis.zip) contains four CSVs and 20 PNGs. Every (angle, coupling, seed) key occurs once, with seed IDs 1–100 reused across all 24 settings. Repeated IDs support paired comparisons. Independence of the 2,400 underlying draws cannot be verified from these exports.

The check script compares both supplied originals to the local copies and every extracted member to the zip. It recovers the three fractions and the 10th, 50th and 90th percentiles of the exported log energy, trace RMS and CTT maximum in all 24 groups. Counts are 1,018 stable, 1,008 amplified and 374 runaway. No missing flags are set. All six top-three mode and power columns are empty in every row. Treat SpecPeak_tr as a numerical column. Its units and precise meaning are missing. A matched value does not identify which Fourier mode was dominant.

A simple rule gives every archived label. Assign runaway if Tr_rms_100 ≥ 10,000, otherwise amplified if E_tr_100 ≥ 1,000, otherwise stable. Section 6.1 mentions three observables but omits cutoffs and logic. The proposed rule is one compatible description. Several other rules can agree on a finite table. Preserve the original labels.

### Energy and normalization

On page 8 the definition is a sum of squared spectral magnitudes. For θ = 0, α = 0.23, seed 26, the archive has E_tr_100 = −650,703,749.1210234, logEtr100 = −30 and missing_flag = 0. This violates that definition. The log value is consistent with a floor at 10⁻³⁰. The cause is unknown. Every other final energy is positive and agrees with its stored log within numerical tolerance. Keep this row in the historical label counts and exclude its energy from positive-only calculations. The aligned final-cell median log changes from 12.95773 to 12.96553, with 99/99 remaining runaway. Neither measured 50% crossing uses this cell.

If the real-space RMS and the spectral energy refer to exactly the same real field and fixed Fourier normalization, Parseval gives a constant ratio E/Tr². Across the positive final rows this ratio ranges from 0.00245 to 36.14. Check which components, weights and zero modes enter each quantity before interpreting either as the square of the other. The spectra, trace definition, explicit operators L and N±, CTT operation, stepping scheme and convergence runs from §10 would be needed to check the proposed mechanism. The archive alone cannot verify concentration, redistribution, conservation or independence of the results from resolution.

### Thresholds and the scalar equation

The crossing calculation linearly interpolates the first bracketing fractions. The aligned 50% result is 0.14 + 0.03 × 0.5 / 0.91. The mixed result is 0.20 + 0.03 × 0.5 / 0.83. The aligned 10–90% width 0.02637 is determined by one interval between two sample points. The mixed curve never reaches 90%. These widths describe interpolation, not statistical uncertainty. The script also reproduces the amplified-or-runaway table.

The paper’s §5 equation is

$$
\dot A=\lambda A-\gamma A^3,\qquad
\lambda=\alpha G(\theta)-\lambda_0,\qquad\gamma>0.
$$

For real A write u = A². Then u̇ = 2u(λ − γu). For u₀ > 0,

$$
u(t)=\begin{cases}
\dfrac{u_0 e^{2\lambda t}}{1+(\gamma u_0/\lambda)(e^{2\lambda t}-1)},&\lambda\ne0,\\
\dfrac{u_0}{1+2\gamma u_0t},&\lambda=0.
\end{cases}
$$

Zero remains zero. A positive λ destabilizes zero, and |A| approaches √(λ/γ) for any nonzero initial state. For λ ≤ 0 the amplitude decays. The derivation supports a stability change of the zero solution. There is no unbounded growth for fixed finite parameters with γ > 0. A large finite threshold crossing can occur below the saturation amplitude. Equating the observed 50% crossing to λ = 0 would require a calibrated measurement model.

### A check using the reported step

At fixed angle and seed the range of E_tr_0/α² across the eight couplings, divided by its mean, is at most 8.16 × 10⁻¹⁶. The initial readout already encodes coupling. At 45° this coefficient varies appreciably across seed IDs. At the other two angles it is essentially constant across seeds. Equal starting energy across the scan would be a different experiment.

For t = 50 or 100 define

$$
Q_t=\frac{E_t}{E_0(t/\Delta t)^2},\qquad
\frac{Q_{100}}{Q_{50}}=\frac{E_{100}}{4E_{50}}.
$$

The largest |Q₅₀ − 1| is 0.0095288. At 90°, Q₁₀₀/Q₅₀ ≈ 1.001781036 for all 800 cases. At 0° and 45° the medians diverge from this reference at different couplings. The original meaning and timing of the E_tr_0 export, including whether it follows one forcing step, are unknown. The ratio is a checkpoint comparison. It does not fit a continuous trajectory.

### Pairing tests

For the 45° comparison, sort by seed ID and rank separately within each checkpoint. All compared values are distinct before rounding. Equal-rank matches count fixed positions of the induced permutation, with expectation one under a random assignment. Spearman uses all displacements. At α = 0.20 the peak scores 0.999964 and energy 0.049301. At α = 0.17 energy still scores 0.95676 despite only five exact matches. A rank count by itself misses this.

For the individual matching check, take the median log₁₀ ratio of the 20 calibration pairs, add it to each candidate’s time-50 log value, and match each time-100 query by smallest absolute log difference. Ties receive equal credit. Compare the same scores with queries randomly permuted relative to their earlier identities. The [full table](time_pairs.csv) uses IDs divisible by five for calibration. The [random split test](split_checks.csv) repeats the chosen 45°, α = 0.20 case with 1,000 splits and permutations from NumPy generator seed 41. Split variability is conditional on the same data. No new independent runs were generated.

At the same endpoint across couplings, the 45° spectral peak at α = 0.20 equals about 3.716778417 times the α = 0.11 peak for each matched seed. The relative range of those 100 ratios is below 8.4 × 10⁻¹⁴. At 90° the maximum change of CTT_max_100 across the eight couplings for a matched seed is below 1.73 × 10⁻¹², while the smallest separation of different seeds at α = 0.02 is 0.0001357. The same-time fingerprints could arise from static initialization or a separable term. Audit the field definitions before ascribing them to memory.

## Reproduction

From this folder in Command Prompt, run the following commands.

```bat
conda activate torment
python -B check.py
python -B figures.py
```

The scripts write derived audit tables and figures in this notebook only. [Source check and statistics](check.py) · [Figure code](figures.py)
