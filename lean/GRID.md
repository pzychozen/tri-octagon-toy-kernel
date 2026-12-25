# Why signed floor access reduces to an intersection

[GridInverse.lean](TriOctagon/GridInverse.lean) and [GridRange.lean](TriOctagon/GridRange.lean) use `TriOctagon.Grid`. They extend [the small-grid proofs](READOUTS.md#signed-grid) to arbitrary **finite positive** dimensions. The source is [SRG Signed Grid Reachability §§2–5](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_SIGNED_GRID_REACHABILITY/publication/v0.1/manuscript/SRG_SIGNED_GRID_REACHABILITY_v0.1.tex#L81). The mathematical domain consists of unrestricted real fields on ℤ/n × ℤ/m. The theorem makes no assumption about sampling a particular initialization.

## The ordinary inverse

The uncompressed map is P(x) = x + Lx/20 + h(x), with h(t) = tanh(t)/10. The periodic second differences have weights 1 and 25/9. The implementation of L counts both directions, also when an axis has length one or two. `singleton` and `two_sites` recover the two small-grid formulas.

The [paper's global inverse theorem](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_SIGNED_GRID_REACHABILITY/publication/v0.1/manuscript/SRG_SIGNED_GRID_REACHABILITY_v0.1.tex#L142) uses Fourier modes and a convex potential. The Lean proof reaches the same conclusion by an independent argument in the sup norm.

1. The diagonal coefficient of L/20 is −17/45 before combining any coincident neighbors. For y ≤ x, monotonicity and an exponential inequality give 0 ≤ h(x)−h(y) ≤ (2/5)(x−y). Consequently the combined diagonal difference is bounded in absolute value by (17/45)|x−y|. See `diagonal_bound`.
2. The four neighbor coefficients sum to 17/45. Thus `residual_bound` gives ‖(P−id)(x)−(P−id)(y)‖∞ ≤ (34/45)‖x−y‖∞. The reverse triangle inequality gives `lower_bound`, with constant 11/45.
3. Since 34/45 < 1, mathlib's global approximation theorem gives a homeomorphism on this complete space. `bijective`, `left_inverse` and `right_inverse` state the resulting ordinary inverse laws.
4. The same norm estimate for the derivative of P−id proves that the derivative of P is invertible everywhere. `smooth`, `derivative_bound`, `derivative_bijective` and `smooth_inverse` certify the two infinitely differentiable maps.

The bound is uniform in the two grid lengths. The proof does not estimate runtime, floating-point conditioning of a particular implementation or the grid's physical interpretation.

## Signed compression and every precursor

Write u = exp(−10), v = exp(10), ε = 10⁻⁶ and f = u − ε. The signed compressor C fixes zero. Otherwise it adds ε to the magnitude, clamps to [u,v], and restores the sign. Its image S is {0} ∪ [−v,−u] ∪ [u,v]. Lean's `scalar_range` and the following lemmas give all preimages.

| Output y | Real inputs q with C(q) = y | Lemma |
| --- | --- | --- |
| 0 | {0} | `zero_fiber` |
| u, −u | (0,f], [−f,0) respectively | `floor_fibers` |
| u < y < v | {y−ε} | `interior_fiber` |
| −v < y < −u | {y+ε} | `negative_interior_fiber` |
| v | [v−ε,∞) | `ceiling_fiber` |
| −v | (−∞,−(v−ε)] | `negative_ceiling_fiber` |
| Outside S | ∅ | `excluded_fiber` |

For every first gain a > 0, the range of Fₐ(x) = C(aP(x)) is the full product of S over the grid. `first_range` proves this and `noninjective` exhibits the loss of uniqueness after compression.

Fix signs σᵢ ∈ {−1,1} and a second gain b > 0. A field Y reaches the signed floor σu precisely when 0 < σᵢ b P(Y)ᵢ ≤ f at each cell. The theorem `access_iff` identifies two-pass access with a nonempty intersection of this capture set and the first-pass range. The formal equivalence also permits other real b because the sign remains inside the test.

`all_precursors` describes [the complete union](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_SIGNED_GRID_REACHABILITY/publication/v0.1/manuscript/SRG_SIGNED_GRID_REACHABILITY_v0.1.tex#L245). Choose any Y from the intersection, choose each zᵢ independently from the fiber of Yᵢ, then take X = P⁻¹(z/a). Every such X succeeds, and every successful X has this form. Access concerns the output on pass two. It need not be a first arrival, a persistent state, or likely under a chosen sampling procedure.
