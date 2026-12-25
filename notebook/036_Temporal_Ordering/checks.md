# 036 · Sources, checks and limits

[Review](README.md) · [Source identities](sources.csv) · [Paper](RGD_Triocta__time_conneciton-1.pdf) · [Implementation](../../../kernel_TO/rgd_connection_diagnostics.py) · [Model](../../../kernel_TO/model_core.py) · [Channel definitions](../../../kernel_TO/definitions.py)

## Three definitions are present

For a series X, write Vₙ for the population variance over w samples. Let D = tJ − tZ. A negative D favors J. A positive D favors Z. Count ties separately.

| Source | Window and threshold | Persistence requirement |
| --- | --- | --- |
| [§3.2, Eq. 3](RGD_Triocta__time_conneciton-1.pdf#page=5) and [§7.2, Eq. 8](RGD_Triocta__time_conneciton-1.pdf#page=15) | Trailing full windows starting at index w−1, strict V < δ | Every endpoint n through n+m inclusive passes. That makes m+1 tests. |
| [§6.4](RGD_Triocta__time_conneciton-1.pdf#page=13) | Trailing full windows, strict V < θ | Every remaining endpoint through the last recorded sample passes |
| [Historical v5](../../../kernel_TO/rgd_connection_diagnostics.py) | Centered zero-padded convolution, V = max(0, E[X²] − E[X]²). The threshold is twice the median of the last L variance estimates plus 10⁻²⁰ | V at n and the mean of V from n through n+h−1 must each be ≤ threshold. The loop excludes the final possible starting index. |

At 300 samples v5 sets w = 30, L = 60 and h = 7. The convolution at n uses positions n−15 through n+14, including zero padding outside the record. Both the centered window and the tail estimate use information from the future of the reported index. This is retrospective timing. Treating it as an online trigger would require a separate design.

The historical recording contains 300 pre-update samples numbered 0–299. Time ends at 14.95, while 300 updates advance the internal counter to 15.0. At index zero the historical vector buffers are zero. Starting at index one, the stored chiral vector equals Re(Ω) × Im(Ω) in these controls, checked to absolute tolerance 10⁻¹³. The raw channel vector has the meaning given in [Paper G, Eq. SA](../../../trioctagon-physics/papers/PAPER_G/v0.1.1/source/paper_g.tex). Its separate ambient attachment W = TC is a different quantity. See also [the Z motion method](../../../trioctagon-physics/docs/methods/Z_MOTION/v0.1/manuscript/NOTE.md).

The code settles J effective = Im(Ω₁ conjugate(Ω₂) Ω₃) and the Euclidean norm of the total three-component Z. It uses the signed axial component for other diagnostics, including sign lock. Neither the signed axial component nor its absolute value can be silently substituted for the vector norm. The symbol k₃ in the historical scan represents a **multiplier** of the base third coefficient, about 6.35310346. The historical model uses a default phase coupling of 0.001. Internal time labels and observer decay carry no calibration to physical time.

## Archive audit

The PDF has the same SHA-256 digest as [the previously stored copy](../../../pdfs_old/RGD_Triocta__time_conneciton.pdf). The identifier visible in Figure 2 resolves to the [metadata](../../../kernel_TO/outputs/rgdconn_20260127_124028_f1c8591b5410_meta.json), [raw CSV](../../../kernel_TO/outputs/rgdconn_20260127_124028_f1c8591b5410_rows.csv) and [post-aggregation](../../../kernel_TO/outputs/rgdconn_20260127_124028_f1c8591b5410_postagg.csv). The grid is 11 ε levels × 11 g levels × 9 third coefficient scales. The raw rows contain seeds 1–32 exactly once per point. No measurement noise or RSB was selected.

| Finite state flag | J defined | Z defined | Rows |
| --- | --- | --- | ---: |
| Yes | Yes | Yes | 27,876 |
| Yes | No | Yes | 20 |
| No | Yes | Yes | 11 |
| No | No | No | 6,941 |

The historical flag checks Ω, κ and time. All 6,952 reported failures say nonfinite Omega. I required the finite flag and both times for ordering. The original post-aggregation used available times even in 11 failed rows, affecting seven cells. There were 869 fully finite cells, ten mixed cells and 210 entirely failed cells. The finite-J fraction differed from the state-finite fraction in 23 cells and the finite-Z fraction differed in seven. The boundaries look similar but the masks are measurably distinct. All three use the same run history and share failure pathways.

For the 27,876 eligible pairs the pooled mean delay is −9.32561. In 23,663 pairs the recorded Z time rounds to exactly 12.80. The much smaller local study in §5.1 and the global grid have different domains and seed counts. Their estimates should stay separate. Finite arithmetic over this horizon does not establish long-time boundedness, and a floating-point overflow does not by itself prove a mathematical blow-up.

## Detector checks

The macro vector is z(cos θ, sin θ, 1), with z = 0.618 ρ cos(3(θ−0.244)) exp(−0.577t), ρ = ‖Ω‖/(1+‖Ω‖) and sector angle θ. Its norm is √2 |z|. At the final 60 samples of the 72 new runs, the largest relative difference between total and macro norms was below 1.16 × 10⁻¹¹. The two times agreed on all 72.

**Exponential control.** For Xₙ = exp(−0.577 × 0.05n), the interior window values are Xₙ times a fixed vector, so Vₙ is proportional to Xₙ². The actual padded tail must still be evaluated. With v5 and 300 samples, V divided by the tail median is 2.00547 at n = 255 and 1.89303 at n = 256. At n = 256 the seven-value mean ratio is 1.60276. The first accepted step is 256, so t = 12.8. The detector also returns 12.8 on the exponential multiplied by the absolute sector cosine. This is a sufficient control for obtaining the number, not an assertion that every Z history is exponential.

**Same trajectories, different arithmetic.** Replacing E[X²] − E[X]² with a direct mean of squared deviations inside the same padded windows changed the local mean J time from 10.278 to 11.769. The historical estimator can lose precision near a large constant. In a separate check against 24 actual archived rows, the regenerated J and Z last-60 means met absolute and relative tolerances of 10⁻¹⁰. The exact Z settling step matched in 24 of 24 and the J step in only 9 of 24. The original execution environment and exact local input archive remain unresolved. This limits exact replay. The archive totals use the stored times directly.

**Paper controls.** I chose w = 30 and m = 6 to give seven strict tests. With trailing variance and δ = 10⁻⁸, all 72 pairs favored J. At 10⁻¹⁰ none had two defined times. A trailing variant calibrated separately to twice each final-60 median plus the floor gave 36 wins each. These settings are sensitivity tests. The exact printed-paper thresholds are unspecified. [Every comparison](local_pairs.csv) · [Summary](control_summary.csv) · [Archived step checks](replay.csv)

## Corrections to keep for a future edition

- **Figure 1, pp. 9–10.** Its color scale tops out at 0.025. With eight seeds and no pooling, even one reversed order has frequency at least 0.125. The text gives 0.125 at the lower-left cell. Document any pooling or recover the local input table before redrawing it. The global grid uses different third coefficient scales.
- **§§6.4 and 7.2.** Under X ↦ aX+b, a full-window variance scales by a². A fixed threshold must scale with it to preserve the result. The v5 relative threshold partly addresses this, with qualifications for the additive floor, padding and roundoff.
- **§7.4.** The printed monotonicity of one settling index follows by inclusion of the admissible starting sets. It cannot establish invariance of the difference of two indices. Likewise, an absent bias crossing alone cannot distinguish an always-active channel from a weak or decaying signal.
- **§7.5.** Majority and mean delay are different statistics. On [the same 24 prefixes](split200_pairs.csv) with w = 30, h = 7, L = 50, the delays were 17 × 0.05, 3 × 0.10, two zeros, −0.20 and −7.85. Thus Z led 20 of 24 times, yet mean D was −0.2875. The long J lead started at zero, which the padded rule permits. Raw ties must be reported before interpreting a low reversal probability.
- **Uncertainty.** The [scan](../../../kernel_TO/scan_rgd_connection.py) and [post-aggregation](../../../kernel_TO/analyze_rgd_rows.py) use Wilson intervals for proportions. §7.3 names Clopper–Pearson. The new [cell table](cells.csv) gives two-sided 95% Clopper–Pearson intervals on valid pairs. With 0 reversals in 8 the upper endpoint is 0.3694, and with 1 in 8 the interval is about [0.0032, 0.5265]. No interval is assigned to an empty cell. §7.5's eight seeds apply to the local experiment, while the global scan uses 32.

## Reproduce locally

From this notebook directory in Command Prompt, with the existing repository and Conda environment available, run

```bat
conda activate torment
python -B archive.py
python -B controls.py
python -B figure.py
```

[Archive audit](archive.py) reads the January rows and writes summaries locally. [Controls](controls.py) binds historical import names to the local package for this process, then runs the unchanged model with the documented Gaussian initialization and seeds. It takes prefixes of the same 600-sample histories for the horizon test. [Matched prefixes](length_pairs.csv) retain individual results. [Figure code](figure.py) uses these local outputs. Calculations use binary64 and complex128, with time comparisons reported on the 0.05 grid. The scripts never write to the original kernel, accepted reference or lab.
