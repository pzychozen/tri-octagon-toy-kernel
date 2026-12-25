# Twisted branches and alternating drift

Run `lake build TriOctagon.D1Signs` from the Lean directory. This checks all thirteen modules below, in the namespace `TriOctagon.D1`. The sources are the [response–drift companion, especially §§3 and 6](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_DRIFT_CORRESPONDENCE_COMPANION/publication/v0.1/manuscript/main.tex) and the [chiral drift paper, D23–D36](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/MEASUREMENT_AND_CHIRAL_DRIFT/v0.1/drift/manuscript.tex). These results discharge several assumptions listed in [the earlier checks](DRIFTCHECKS.md).

**RD-01 is proved for the native equations.** There is one coefficient ball for the positive aligned and two conjugate chiral profiles over 0 ≤ h ≤ 1/4. The profiles solve the equations on the regular domain. The radius is qualitative. The existence proof includes the endpoints and gives no attraction claim.

**DRIFT-01 and RD-02 now reduce to one scalar coefficient.** The selected rate has an analytic symmetric quotient by the alternating product. The cubic term and absence of a quartic term are proved in every centered direction. The formalized sign comparison requires positivity of the quotient at the reference for each h. The exact numerical identification of the reference coefficient with D36 remains a separate input.

## Native map and analytic solution

The wells are 1 + x, with (ε, g, λ) = (h, h/6, h/30). The reference entries are qⱼ/√2, where q₀ = 1, q₁ = (−1 + i√3)/2 and q₂ = conjugate(q₁). A displacement y consists of three complex entries and one real rate. Writing w = 1 + y.1 and ν = y.2, the actual state is the reference times w componentwise.

1. [D1Coordinates](TriOctagon/D1Coordinates.lean) proves `prestage` and `kick_embed`. The signed nearest-neighbor coefficients in the normalized graph survive the coordinate change. The cube-root factors disappear from the harmonic-three sine on every regular prestage.
2. [D1Residual](TriOctagon/D1Residual.lean) uses the rotated residual in D34 with E(h,t) computed by the analytic divided difference of 1 − exp(−it). `E_zero` gives it at h = 0. `native`, `generator_root` and `slice` recover the native relative equilibrium, its generator endpoint and the reference-specific phase gauge.
3. [D1Regular](TriOctagon/D1Regular.lean), [D1Differential](TriOctagon/D1Differential.lean) and [D1Border](TriOctagon/D1Border.lean) prove joint analyticity at every reference and compute the full seven-row derivative in the unknowns. Eliminating the radial variables in the kernel gives (1 − 3h)vᵢ = 30ν with Σvᵢ = 0. Thus `border_injective` holds for every h < 1/3. This argument keeps the unstable directions and needs no estimate of a matrix condition number.
4. [D1Implicit](TriOctagon/D1Implicit.lean) applies the analytic inverse theorem to the map (p,y) ↦ (p,R(p,y)). `glue` obtains a single uniqueness radius along the compact set of reference parameters before choosing any solutions. Agreement with the local inverses proves joint analyticity.
5. [D1Aligned](TriOctagon/D1Aligned.lean) proves the aligned analytic germ independently. The explicit bound on the centered remainder is ‖r − 1 − (2/5)x‖∞ ≤ 3‖x‖∞² locally.
6. [D1Domain](TriOctagon/D1Domain.lean) combines these results in `matched`. The theorem supplies a `Family` on an open sup-norm ball in all three coefficient coordinates, hence also a permutation-invariant ball on the centered plane. `witnesses` verifies both chiral native advances ±hν and a fixed aligned state at the same parameters. The sign of Im(conjugate(z₀)z₁) distinguishes the two chiral branches even when ν = 0. `zero_selected` verifies both generator equations. The actual zero-step update is still the identity.

## Why the difference product appears

[D1Symmetry](TriOctagon/D1Symmetry.lean) proves that reflecting labels i ↦ c − i and conjugating the normalized oscillators preserves the residual while reversing the rate. Local uniqueness gives the sign rule for every transposition and invariance under cyclic shifts. Consequently equality of any two coefficients forces the selected rate to vanish.

[D1Division](TriOctagon/D1Division.lean) proves a multivariable analytic division lemma. For a projection Q copying one coordinate over another, the difference of a degree n + 1 multilinear term at x and Qx telescopes over its slots. Each difference contains the same scalar coordinate gap. The remaining series converges on a smaller ball. [D1Factors](TriOctagon/D1Factors.lean) applies this three times and checks vanishing on the remaining planes after each division, including their intersections.

[D1Quotient](TriOctagon/D1Quotient.lean) proves `uniform_division` with the same analytic quotient S = `dividedRate y` on a common local domain. The explicit identity is

    ν(h,x) = (x₀−x₁)(x₁−x₂)(x₂−x₀) S(h,x).

The quotient is invariant under each reflection. On the ray x = (−t,0,t), the rate is odd. [D1NoQuartic](TriOctagon/D1NoQuartic.lean) uses the vanishing sum of the three reflected copies of a centered direction to prove `centered_expansion` for every such direction x,

    ν(h,tx) = S(h,0) A(x) t³ + O(t⁵).

Here h and x are fixed for the remainder. The proof does not assume oddness for general rays.

## Remaining scalar input

[D1Signs](TriOctagon/D1Signs.lean) isolates D36 as `RayInput`, the limit of ν(h,(−t,0,t))/(2t³) equaling cD(h) as t tends to zero through nonzero values. The existence of this limit and its equality to S(h,0) are already proved by `ray_limit`. The earlier `ResponseDrift.lowerJet_coefficient` checks the algebraic substitution of the published jets. A derivation of those jets and their contribution to the balance from the analytic solution is still needed to evaluate the limit independently.

- `all_directions` identifies the cubic coefficient in every centered direction from that single limit at the selected h.
- `positive_quotient` obtains strict positivity from that input for each h in the interval.
- `sign_comparison` needs only S(h,0) > 0 for every h in the interval. It gives a common radius on which the normalized aligned obstruction and the chiral rate have identical zeros and signs, with a positive analytic ratio even on the equality planes. These are observables of different states. The comparison cannot select which state is realized.
