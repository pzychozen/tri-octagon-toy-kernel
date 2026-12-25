# Aligned response and selected phase advance

These proofs use sections 3–7 of the [response and drift companion](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_DRIFT_CORRESPONDENCE_COMPANION/publication/v0.1/manuscript/main.tex) and D30, D39–D40 and Appendix A of the [drift paper](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/MEASUREMENT_AND_CHIRAL_DRIFT/v0.1/drift/manuscript.tex). All declarations below are in `TriOctagon.ResponseDrift`. Build the entire chain with `lake build TriOctagon.AlignedBranch`.

The site indices are 0, 1 and 2. The wells are 1 + x and the step parameters are (h, h/6, h/30). The comparison interval is 0 ≤ h ≤ 1/4. A is (x₀−x₁)(x₁−x₂)(x₂−x₀). The radius product V uses the opposite orientation.

## Existence and distinction of the states

- [AlignedBranch](TriOctagon/AlignedBranch.lean) proves `aligned_exists` for every x with sup norm ≤ 1/10, including coefficients off the centered plane. For r = 1 + y the aligned equation becomes y = lin(x + xy − 3y² − y³), with componentwise products and lin(a)ᵢ = 2aᵢ/5 + Σa/30. The map contracts by at most 1/2 on the closed ball of radius ‖x‖. This explicit radius concerns the aligned profile only.
- [MatchedBranches](TriOctagon/MatchedBranches.lean) proves `aligned_unique` among **all** positive profiles by comparing the largest component ratio. `aligned_tangent` solves the centered linearized equation. For RD-01, `common_radius` turns the pointwise residual hypotheses in `LocalData` into one neighborhood and one closed ball of unique roots over the full h interval. Its hypotheses include the preconditioned map, vanishing unknown derivative at the reference, continuity, differentiability and any required regularity predicate. [The analytic branch proof](TWISTED.md) now verifies the native residual and constructs both analytic branches.
- [SelectedAdvance](TriOctagon/SelectedAdvance.lean) proves `radial_fixed`, `conjugate_rate`, `distinct_states` and `nonselection` for the native step. For RD-04, given a relative equilibrium with a nonzero first site and 0 < |ω| < π, the three states realize distinct signed advances at identical parameters. A function of the common aligned diagnostic alone cannot recover them all. [D1Orders](TriOctagon/D1Orders.lean) supplies that state in `actual_nonselection`. At h = 0 the actual map is the identity by `zero_step`.

## Factorization and powers of h

- [ResponseDrift](TriOctagon/ResponseDrift.lean) proves each coefficient difference equals the corresponding radius difference times a strictly positive factor. Thus A = −VQ. The existing cycle obstruction equals h³ times `normalized`, and `normalized` equals A times the explicit quotient SC. Both identities include repeated coefficients. `generator` gives the extension at zero. `leading_response`, `lower_response` and `lower_drift` evaluate and bound the reference factors.
- [DriftFactors](TriOctagon/DriftFactors.lean) proves RD-02's `uniform_factors` and `correspondence`. Given an analytic aligned profile and the selected analytic drift quotient with the paper's reference values, compactness gives uniform local positivity and analyticity of the ratio. The sign and zero comparison uses those positive factors. [D1Correspondence](TriOctagon/D1Correspondence.lean) now supplies the actual quotient and verifies its positive reference value.
- [DriftScaling](TriOctagon/DriftScaling.lean) proves RD-03's `scales` and `nonzero_limits` for a fixed aligned profile and analytic selected quotient s(h) with s(0) > 0. At distinct coefficients the leading orders of the raw product, selected rate and selected advance are h³, 1 and h, with remainders O(h⁴), O(h) and O(h²). The normalized coefficients can survive at h = 0 even though both discrete quantities vanish.

## Cubic check for DRIFT-01

[TwistBalance](TriOctagon/TwistBalance.lean) proves `finite_balance` for native relative equilibria and `generator_balance` for solutions of the generator equation. `lowerJet_coefficient` substitutes the first two source jets into the cubic weighted balance. With u₁ = (u,0,−u), v₁ = (v,−2v,v), u₂ = (y,w,y), v₂ = (f,0,−f), the two scaled kick patterns use a = −3v/(10−3h) and b = −3(f−uv)/(10−3h). The coefficient checked is

    3ν₃ = 2[(2y+u²+v²)−(2w+4v²)]a + 4ub + h²a³.

The result is ν₃ = 2cD(h). The substitution is exact. The jet equations and extraction of this degree from the weighted balance are inputs. On the ray (−η,0,η), `ray_factor` gives A = 2η³ and `cubic_ray` gives the odd rate 2cD(h)η³ + O(η⁵) from an analytic even quotient with that reference value. [D1Ray](TriOctagon/D1Ray.lean) derives the jets from the native equations and [D1Uniform](TriOctagon/D1Uniform.lean) gives one fifth-order bound over the step interval. [D1Orders](TriOctagon/D1Orders.lean) applies the small-step orders and nonselection proofs to those states.
