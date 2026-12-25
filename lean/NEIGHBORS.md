# Geometry inside a row and across a switch

These modules formalize the particle amplitude stage of Tower II. The incoming distances and directed incidences are fixed before movement. Neither within-pass positional fusion nor later positional noise re-enters this calculation. The [January signed grid](GRID.md) uses different coefficients and a different choice of neighbors.

## Fixed selection and boundary exchange

[Neighbors.lean](TriOctagon/Neighbors.lean) uses `TriOctagon.Neighbors`. See [SRG Geometry §§3–5](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_GEOMETRY_LOCAL_RESPONSE/publication/v0.1/manuscript/SRG_GEOMETRY_v0.1.tex#L302).

The finite index type enumerates the currently selected neighbors. Set uⱼ = χⱼ/(dⱼ+δ), wⱼ = uⱼ/∑uₖ, R̄ = ∑wⱼRⱼ and ℓⱼ = d′ⱼ/(dⱼ+δ). The frequency matches χⱼ remain fixed. The variable of differentiation is a geometric parameter.

* `distance_derivative` checks the ordinary directional formula for nonzero separation in three coordinates. `raw_derivative` differentiates each shifted weight. `normalized_derivative` gives R̄′ = −∑wⱼ(Rⱼ−R̄)ℓⱼ after differentiating the common denominator.
* `row_derivative` gives q′ = baβR̄′ at strict activity, with the selected additive term fixed. `equal_response` gives zero for constant neighbor amplitudes. The derivative concerns the precompression row on a region of constant selection.
* At an isolated switch, S and V are the limiting common raw sum and weighted numerator. `side_limit` and `candidate_limit` take the corresponding limits for either side, allowing different candidate weights. `exchange_contrast` subtracts the two separately normalized means. `exchange_jump` gives Δq = b(aβΔR̄ + η_B R_B − η_A R_A), with `no_jump` giving the exact cancellation condition for b > 0.

Selection, the existence of limiting distances and the absence of simultaneous guard events are premises of the application. The module does not locate switch times or assign a row at an exact tie.

## When compression hides a jump

[Plateaus.lean](TriOctagon/Plateaus.lean) uses `TriOctagon.Plateaus` and [SRG Geometry §6](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_GEOMETRY_LOCAL_RESPONSE/publication/v0.1/manuscript/SRG_GEOMETRY_v0.1.tex#L568). `log_branch` reconciles the log-domain clip with the direct magnitude clamp. Here ε = 10⁻⁹ and the bound is 9. With f = exp(−9)−ε and h = exp(9)−ε, **distinct nonzero inputs** have equal outputs exactly when their signs agree and both magnitudes are ≤ f or both are ≥ h. See `same_plateau`, `continuous_nonzero` and `jump_limit`. `interior_difference` preserves the signed difference in a common unclipped branch. A zero limiting input requires extra information about the approach.

## Equality and two different minimal examples

[Splitting.lean](TriOctagon/Splitting.lean) uses `TriOctagon.Splitting` and [SRG Amplitude Equality §§2–5 and Appendix A](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_AMPLITUDE_EQUALITY/publication/v0.1/manuscript/SRG_AMPLITUDE_EQUALITY_v0.1.tex#L223).

The source accepts equality at the activity threshold 10⁻¹⁰. `active_equal` and `all_active` permit different finite neighbor sets and any common final compressor. Equal incoming amplitudes and a common frequency close the outer enhancement guard, so every active row returns the same scalar. The hypothesis must hold at each pass where the result is used.

| Mechanism | Lean statements | What differs |
| --- | --- | --- |
| Common frequency, mixed processing | `singleton_agrees`, `two_agree`, `three_positions`, `skipped`, `common_split` | One site supplies no pair. With two, the common horizon and reciprocal distance give identical status even at zero separation. At positions 0, 1/2, 3 with horizon 1, two sites are active and the third skips. Their compressed gap is b r sin(61π/125)/100 > 0. |
| Two active rows at different frequencies | `active_bands`, `guard_open`, `tower_tests`, `both_enhanced`, `bands_split` | At positions 0, 1/2, the two source bands −1 and 0 give Ω/φ and Ω, with Ω = 61/250. Both rows are active. Both have the same strictly positive full enhancement. It cancels in the difference, leaving b r [sin(2πΩ)−sin(2πΩ/φ)]/100 > 0. |

Both fixtures fix r = 1/5, incremented clock 1 and compression bound 9. The enhancement retains all four ratio powers, strict guards and the list of tower frequencies with multiplicities. `source_gain` and `source_splits` only need a normalizer at least |H(0)|, as supplied by any maximum over a sample containing zero plus the nonnegative source offset. There is no need to replay the 50,000 samples or assume their rounded maximum. The conclusions concern prescribed incoming rows, without a future-motion or sampling claim.
