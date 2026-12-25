# 034 · Derivations and paper notes

[Review](README.md) · [PDF](Three_way_test_model.pdf) · [Source](threeway_dual_scan.py) · [Archive](log_runs.zip) · [Derived table](phase_scan.csv)

The paper describes numerical evidence. The calculations below are a separate notebook contribution dated 24 December 2026. They apply to this reciprocal quartic family with real parameters. I use A > 1 throughout, which includes the supplied runs. All quotients require a nonzero denominator.

## A quarter-turn, followed by a square

Use the scan sign and write

    E = A + 1,     β = B/E
    N = A x⁴ − B x² + 1,      D = x⁴ − B x² + A,      f = N/D.
    N − D = (A − 1)(x⁴ − 1)
    N + D = E(x⁴ − 2β x² + 1).

Reversing the coefficients gives f(1/x) = 1/f(x) wherever both sides exist. Also f_scan(x) = f_paper(ix), since i⁴ = 1 and i² = −1. This is a change of input coordinates over the complex plane. A comparison restricted to the same real x in both versions would compare different values.

**Plus.** The admissible roots of x⁴ = 1 are fixed. In the open region |β| < 1 these are ±1 and ±i. The code targets the two real roots. Its two side labels report the same stiffness by even symmetry.

**Minus.** Put z = x². Then z² − 2βz + 1 = 0. For |β| < 1,

    z = β ± i√(1 − β²),       |z| = 1
    x = ±exp(±iθ),             θ = ½ arccos β.

This proves zero radial drift throughout the open region. There are no real minus roots there. For each real target the nearest conjugates tie. A phase comparison needs a consistent quadrant or continuous branch tracking. The scan's distance rule alone leaves the tie unresolved geometrically.

At β = ±1 the repeated z = ±1 gives N = D = 0 at the candidate minus locks. Cross-multiplication introduces invalid candidates there. For β > 1 the two z are real positive reciprocals. For β < −1 they are real negative reciprocals. The resulting x lie off the unit circle. At A = 1 the original quotient equals one everywhere it is defined, outside the analysis above.

**Connection with [004](../004_Reciprocal_Asymmetry/REVIEW.md).** Its positive-real comparison uses |a/b − b/a|. Extend only the difference of reciprocal ratios to complex z. On this unit circle |z − 1/z| = 2√(1 − β²), exactly the distance between the two squared roots. The normalized ladder in 004 uses a further factor. This observation neither identifies the two sets of parameters nor establishes twelve-phase locking.

## Recovering the angle from stiffness

At a lock, f′ = (N′ − fD′)/D. The real plus slope magnitude is 4(A − 1)/(E − B), and the imaginary plus slope magnitude is 4(A − 1)/(E + B). At a minus lock,

    D = −(A − 1)(x⁴ − 1)/2
    N′ + D′ = 4E x(x² − β) = 2E(x⁴ − 1)/x
    f′(x) = −4E/[(A − 1)x].

Hence in the unit region, using the real plus anchor,

    S₊ = 4(A − 1)/(E − B),       S₋ = 4E/(A − 1)
    S₊ S₋ = 16/(1 − β) = 8/sin²θ
    θ = arcsin √(8/(S₊ S₋))       for 0 < θ < π/2.

One can even recover A = (S₋ + 4)/(S₋ − 4) and B = (A + 1)cos(2θ) in this region. A useful independent control is to hold β fixed by taking B = β(A + 1) as A varies. Then the two slopes vary inversely while the lock angle is fixed. This is a proposed control, absent from the supplied runs.

The logger stores L = ln(S + ε) with default ε = 10⁻³⁰. Use S = exp(L) − ε for exact algebra. At the scale of the archived slopes this offset is below double precision. The numerical angle check uses exp(L) and the high-precision contrast check retains ε.

## Why the observed exponent is usually one

Use the scan convention ΔL = L_special − L_control. Write S = 4u/v where u, v are positive. Along either control take (u,v) to (u + mδ, v + nδ). Factoring δ before taking the logarithm gives

    ΔL = log1p(4δ(nu − mv) / {v[4(u + mδ) + ε(v + nδ)]}).

The leading power is exactly one whenever nu − mv ≠ 0. When nu = mv this contrast vanishes identically. Values below are the coefficients of δ at (π,e), rounded to ten decimals.

| Protocol | Branch | u | v | m | n | lim ΔL/δ |
| --- | --- | --- | --- | ---: | ---: | ---: |
| B only | plus | A − 1 | E − B | 0 | −1 | −0.7025872229 |
| B only | minus | E | A − 1 | 0 | 0 | 0 |
| Antisymmetric | plus | A − 1 | E − B | 1 | 2 | +0.9382322389 |
| Antisymmetric | minus | E | A − 1 | 1 | 1 | +0.2254891999 |

For angular displacement use **control minus special** in radians, so a positive value means counterclockwise. Put A_control = A + mδ, B_control = B + hδ. The cosines differ by δ(h − mβ)/(E + mδ). The difference-of-cosines formula then gives a stable expression even at k = 1000.

    Δβ = δ(h − mβ)/(E + mδ)
    θc = ½ arccos(β + Δβ)
    θc − θ = −arcsin[Δβ / (2 sin(θc + θ))].

The initial rates are −0.1600154965 rad per unit δ for B only and +0.2650396389 for the antisymmetric control. A direct angle subtraction using k + 65 decimal digits agrees with the factored formula to relative error below 10⁻⁵⁵ at k = 1, 16, 20, 21, 500 and 1000 for both protocols.

## Relation to the modal experiment

The [linear control in 033](../033_Quantum_Postulates_and_Modal_Stability/checks.md) has trace a + ρ and determinant aρ − γ(1 − ρ). Taking ρ = 0, γ = −1 and a = 2β gives exactly the minus polynomial in z. For the printed sign replace β by −β. Direct substitution in (X,M) → (aX − M,X) preserves

    Q = X² + M² − aXM = (X − aM/2)² + (1 − a²/4)M².

This is positive definite for |a| < 2. The transformation is a rotation in suitable coordinates. In fact W = X − exp(−2iθ)M obeys W′ = exp(2iθ)W and |W|² = Q. Thus the plotted ellipse and the unit multipliers can coexist. This control was selected to represent the polynomial. It makes no claim of a time law in the original paper or of a measured kernel parameter.

The [module check](check_modes.mjs) imports the lab's actual spectrum and 60-step recurrence. Both signs for all three parameter pairs gave unit boundary, maximum eigenvalue error below 1.6 × 10⁻¹⁶ and maximum change in Q below 1.2 × 10⁻¹⁵ from (1,0).

## Reading the archive

All three local source copies match their supplied files by SHA-256. ZIP integrity passed. The [independent checker](check_archive.py) reads the twelve CSVs directly and does not run the original scanner.

| Experiment | Protocol | k | Replicates per k | Rows including both branches and sides |
| --- | --- | --- | ---: | ---: |
| 1 | B only | 1–1000 | 1 | 4,000 |
| 2 | Antisymmetric | 1–1000 | 1 | 4,000 |
| 3 | Antisymmetric, no noise | 1–20 | 4,096 | 327,680 |
| 4 | Antisymmetric, shared noise | 1–20 | 4,096 | 327,680 |

All 663,360 replicate rows were valid. Recomputed means and 95% interval endpoints matched all 16,320 summary/contrast row pairs using the archived double-precision data. The maximum lock residual was 2.34 × 10⁻¹⁵, the maximum saved radial deviation was 2.23 × 10⁻¹⁶ or less and the angle reconstructed from the two slopes agreed with the recorded coordinates within 4.45 × 10⁻¹⁶ radians. These are consistency checks. They count symmetry-related and repeated values.

Experiment 3 repeats a deterministic comparison 4,096 times per k. Experiment 4 matches the default seed 0 and paired Gaussian perturbations of scale 10⁻⁶ on both parameters. The script draws once and reuses each noise pair across all k, special and control. This probes sensitivity to moving the common baseline. Independent measurement noise would require a different design.

**Detection.** In the float backend the flag is |ΔL| > 50 ε_machine max(1, |L_special|, |L_control|). The high-precision backend substitutes its own epsilon. A separate aggregate confidence interval can optionally enter the trust rule. At k = 13 the noisy minus branch has a positive interval for the mean but only 1,006 of 4,096 individual values pass the numerical threshold.

| Antisymmetric k | No noise, plus | No noise, minus | Paired noise, plus | Paired noise, minus |
| ---: | ---: | ---: | ---: | ---: |
| 12 | 4096 | 4096 | 4096 | 4096 |
| 13 | 4096 | 0 | 4096 | 1006 |
| 14 | 0 | 0 | 0 | 0 |

**Precision.** Float arithmetic runs through k = 20. The perturbations vanish when added to the baseline at k = 16–20. Starting at k = 21, the deterministic runs switch to mpmath. The ordinary difference column subtracts two values already rounded to binary64. It stays zero even when the per-replicate **logS_diff_str** retains a signal. Taking the largest passing k as a continuous trust interval would conceal this gap.

Of the 7,840 high-precision rows, 5,880 have a nonzero theoretical response. The direct strings agree with the factored formula to relative error below 2.17 × 10⁻⁴⁰. The other 1,960 rows are B-only minus. Their largest residual divided by δ is below 2.02 × 10⁻⁸⁰. At k = 1000 the antisymmetric plus signal is approximately 9.38232 × 10⁻¹⁰⁰¹. Its existence can be checked in the stored difference string, even though the stored coordinates have far fewer significant digits.

[phase_scan.csv](phase_scan.csv) retains the positive-side deterministic difference strings and adds theoretical comparisons, including the gap. The calculated values were obtained with 80-digit factored arithmetic and exported to 28 significant digits. They are separate from the historical outputs.

## Suggested paper edits

- **Pages 3–5.** Specify the sign convention, which pair of plus roots was sampled, and how conjugate ties are handled. The printed and scanned conventions agree after rotating the input and the anchors together.
- **Pages 5–7 and Figures 2 and 5.** Describe detectability as a numerical tolerance fraction. Report sign consistency and interval exclusion separately if desired. Both Monte Carlo folders use the antisymmetric protocol. The archive supports comparison of both directions in deterministic scans only.
- **Pages 6 and 12–14.** Figures 1 and 4 visibly show k up to about 15. To plot the full scale, use the direct high-precision strings and mark the missing float interval. The analytic formula supplies a separate comparison curve. There are 1,000 requested exponents from 1 through 1,000.
- **Pages 9–11.** State the unit-circle condition, distinguish the fixed plus locations from moving minus locations, and qualify direction independence with the B-only minus counterexample. A zero modulus change is exact in this region.

## Reproduce the notebook checks

In Command Prompt, from this review folder, run the following. Only the last command writes the derived table and figure.

    conda activate torment
    python -B check_archive.py
    node check_modes.mjs
    python -B phase_table.py
