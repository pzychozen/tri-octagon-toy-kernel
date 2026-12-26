# One shared mode of the recorded triad

[Readout](web/focus-run.js) · [Independent tests](tests/focus-run.mjs) · [Saved seed 24 example](runs/20261224-221506-46baac/result.json)

In the saved example, **99.9859% of the squared amplitude lies on the common mode at sample 554**. At sample 1063 the angles agree even more closely, yet the common share falls to **62.5670%**. The magnitudes explain the difference. Angular agreement does not guarantee equal contributions.

These are passive measurements on the three recorded complex channels. A shared component in channel space does not establish a spatial focus, a frequency lock over time, toroidal pressure or physical energy. A spatial or dynamical interpretation requires an extra rule.

## Three tests that answer different questions

The [experiment recorder](experiment.py) stores \(\Omega_j=m_j e^{i\theta_j}\) as mag0 through mag2 and arg0 through arg2 in radians. Let \(M=\sum_j m_j>0\).

* **Angular alignment** is \(A=|\sum_j\Omega_j|/M\). It equals one when all active channels point the same way in the complex plane. A single active channel satisfies this by itself. The [existing coherence](v40/phase_triad_sync.py) is \(|\sum_j e^{3i\theta_j}|/3\). Three equal channels separated by 120° give existing coherence one and angular alignment zero.
* **Panel imbalance** is \(B=|\sum_j m_j e^{2\pi i j/3}|/M\). Assign the magnitudes to the three fixed equally spaced bearings. Small \(B\) means the lateral resultant is small. Zero requires equal magnitudes. The formula ignores oscillator phases and cannot locate a physical meeting point. Permuting the channels changes no resultant length.
* **Dominance** is \(\Delta=\widehat Z_{\rm vec}\cdot\widehat Z_{\rm macro}-\widehat Z_{\rm vec}\cdot\widehat Z_{\rm chiral}\). The screenshot's three traces are two projections and their difference. [TORMENT](kernel_torment/core.py) constructs the vector as a blend of the other two. Equal projections can occur with quite different underlying vectors. The [historical writer](v40/reference_core.py) replaces normalized vectors below norm \(10^{-12}\) by zero. The observer preserves the recorded Δ and excludes those samples from directional comparisons. Sample zero is pre-step and may have no resolved Z directions.

## A single measurable share

Take the orthogonal projection onto \(u=(1,1,1)/\sqrt3\). With \(P=\sum m_j^2\), the normalized share is

\[
 F=\frac{|u^\ast\Omega|^2}{P}
   =\frac{|\Omega_0+\Omega_1+\Omega_2|^2}{3P}
   =\frac{A^2}{1+2B^2}.
\]

The last identity follows from the three pairwise cosines of −1/2, which give \(2M^2B^2=3P-M^2\). Thus \(F=1\) precisely when all three complex entries are identical and nonzero. The remainder is measured independently as \(\sum_{i<j}|\Omega_i-\Omega_j|^2/(3P)\), avoiding subtraction near perfect coincidence. Both are dimensionless. The other two Fourier modes carry this remainder together.

The earlier isolated triangle graph has \(D=3uu^\ast-3I\). Its isolated update \(I+gD\) leaves the common component unchanged and multiplies each transverse component by \(1-3g\). For nonzero output this yields

\[
 F'=\frac{F}{F+(1-3g)^2(1-F)} .
\]

At \(g=1/3\) this projects onto the common mode. A state with zero common component becomes the zero state and has no defined fraction. At \(g=2/3\) the transverse direction flips while its size stays fixed. That flip alone cannot increase \(F\). The calculation deliberately excludes the onsite nonlinearity and phase update. Applying it as a predictor of the complete native step would be unjustified.

## What the recorded run says

Seed 24, \(g=0.6625\), \(\epsilon=0.003\), phase parameter zero, \(dt=0.02\). The following are zero-based saved sample indices.

| Sample | t | A | B | F | Δ |
|---:|---:|---:|---:|---:|---:|
| 10 | 0.20 | 0.39696315 | 0.254409 | 0.139519 | +0.01911 |
| 346 | 6.92 | 0.99999926 | 0.002969 | 0.999981 | +0.10617 |
| 554 | 11.08 | 0.99999998 | 0.008407 | 0.999859 | −0.04375 |
| 1063 | 21.26 | 1.00000000 | 0.546940 | 0.625670 | −1.96283 |
| 3700 | 74.00 | 1.00000000 | 0.377451 | 0.778248 | unresolved |

Sample 554 is a close visual match to the supplied crop. The crop does not uniquely identify its source. Values in the table are rounded.

For the illustrative cuts \(A\ge0.99\), \(B\le0.05\) and \(|\Delta|\le0.05\), there were 4,898 aligned and 635 balanced samples, with 635 meeting both criteria among 5,000 valid triads. Only 2,322 samples had three resolved Z directions. Of those, 133 had small dominance and 118 met all three criteria. Counting every raw near-zero Δ without checking vector norms would give 1,495. With the separate cut \(F\ge0.99\), 657 of the 5,000 samples qualified, including 115 with small resolved dominance. These are observations along one trajectory with chosen display thresholds. There is no independent replication in these counts.

## Verification

From this Lab folder in a Conda-enabled Command Prompt, run

~~~cmd
conda activate torment
node tests\focus-run.mjs
~~~

The test compares all 5,000 rows against the three normalized Fourier projections. Maximum absolute discrepancy was \(8.89\times10^{-16}\) or less. It also checks the isolated graph identity at four couplings per sample, independent geometric sums, a lone active channel, three equal phases, a 120° split, zeros, missing fields, tiny and very large magnitudes, rescaling, rotation and cyclic relabeling. The original series is frozen during the test. Only finite nonnegative magnitudes with a positive maximum and finite phases receive a defined share. The readout scales by the largest magnitude before computing ratios. A vanishing norm has no assigned direction or mode fraction.
