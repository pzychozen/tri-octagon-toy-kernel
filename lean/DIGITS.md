# Raw decimal contributions and adjacent pairs

The [SRG Contribution Geometry manuscript](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_CONTRIBUTION_GEOMETRY/publication/v0.1/manuscript/SRG_CONTRIBUTION_GEOMETRY_v0.1.tex) assigns a contribution to each depth of a four-factor decimal product. The integer digit has depth zero. These results concern decimal representation. Depth does not advance the native dynamics.

## Certifying the input digits

[DigitInputs.lean](TriOctagon/DigitInputs.lean) uses `TriOctagon.Digits`. The four inputs are π, exp(1), φ = (1+√5)/2 and γ = ζ(3)/(π exp(1) φ). Here ζ(3) is defined by the positive series ∑ₙ≥₁ 1/n³. `series_summable` proves convergence.

To certify six decimal places we use a shorter estimate than the [manuscript's full input certificate](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_CONTRIBUTION_GEOMETRY/publication/v0.1/manuscript/SRG_CONTRIBUTION_GEOMETRY_v0.1.tex#L539). For n ≥ 25, write T(n) = 1/((n−1)n(n+1)). The ratio of 1/n³ to T(n) lies between 624/625 and 1. Telescoping gives ∑ₙ≥₂₅ T(n) = 1/1200. Together with the first 24 terms this yields `zeta_bounds`. Mathlib's π and exponential bounds and the square-root identity supply the other estimates. `prefixes` proves the four floors after multiplication by 10⁶ equal 3141592, 2718281, 1618033 and 86994. Thus γ begins 0.086994… .

## What changes when one more digit is included

[Digits.lean](TriOctagon/Digits.lean) uses the same namespace. `digit` takes the natural floor of x·10ⁱ modulo ten. `four` convolves the first and second streams, the third and fourth streams, then the two results. Each coefficient cₖ is the sum over nonnegative indices totaling k. The weight is wₖ = cₖ/10ᵏ.

* [SRG-DIGIT-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_CONTRIBUTION_GEOMETRY/publication/v0.1/manuscript/SRG_CONTRIBUTION_GEOMETRY_v0.1.tex#L135). `four_agree` and `permanent` work for arbitrary natural streams. Through depth m the raw coefficients depend only on the inputs through m. `reversal` proves that the signed imbalance of depths 2 and 3 changes from 1/119 with two decimal places to −7/247 in the full profile. At depth 3 the contribution changes from 0.472 to 0.508.
* [SRG-DIGIT-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_CONTRIBUTION_GEOMETRY/publication/v0.1/manuscript/SRG_CONTRIBUTION_GEOMETRY_v0.1.tex#L384). `unique_max` proves that 0.508 at depth 3 exceeds every other raw weight. The proof checks depths 0 through 6 using the certified inputs. The bound `coeff_le` uses at most (k+1)³ terms each at most 9⁴. This looser count still bounds the weight at k = 7 by 0.3359232. The induction in `tail` covers the entire remaining sequence.
* `canonical` proves (10u−v)/(10u+v) ≥ 1/19 for u ≥ 1 and 1 ≤ v ≤ 9, with equality exactly at (1,9). This includes all positive adjacent canonical decimal digits. `anchor` checks 7/247 < 1/19 for comparison.

The permanence result concerns coefficients before carrying. No claim here certifies the paper's complete saved digit arrays, all carry cascades or a global nearest pair by relative imbalance. The manuscript's [question about later pairs](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_CONTRIBUTION_GEOMETRY/publication/v0.1/manuscript/SRG_CONTRIBUTION_GEOMETRY_v0.1.tex#L638) stays open.

## Transport between overlapping pairs

[PairShift.lean](TriOctagon/PairShift.lean) uses `TriOctagon.PairShift` for [SRG-DIGIT-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_CONTRIBUTION_GEOMETRY/publication/v0.1/manuscript/SRG_CONTRIBUTION_GEOMETRY_v0.1.tex#L297). For a positive triple (a,b,c), define R = (a+b)/2, X = (a−b)/2, H = √(ab) and ρ = log(a/b)/2. Advance the pair to (b,c).

* `scale_ratio`, `height_ratio_sq` and `eta_diff` give s = H′/H = √(c/a) and η = ρ′−ρ = log(b²/(ac))/2.
* `multipliers` proves s exp(η) = b/a and s exp(−η) = c/b. `scaled_boost` identifies s cosh η and s sinh η with the rational diagonal and off-diagonal entries. `step` checks their action on (R,X).
* `determinant` and `bilinear` give det M = c/a and the identity MᵀJM = (c/a)J on arbitrary vectors, with J = diag(1,−1). `fixed_iff` and `scaling_iff` characterize s = 1 and η = 0.
* `first_shift` checks the exact initial matrix using the proven weights. `telescoping` sums ρ across any contiguous positive block, including a singleton. Its hypotheses exclude zero layers.

Run from `lean/` with `lake build TriOctagon.DigitInputs TriOctagon.Digits TriOctagon.PairShift`.
