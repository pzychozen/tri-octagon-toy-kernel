# Twisted branches and alternating drift

Run `lake build TriOctagon.D1Orders` from the Lean directory. This checks all 25 modules below, in the namespace `TriOctagon.D1`. The sources are the [response–drift companion, especially §§3 and 6](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_DRIFT_CORRESPONDENCE_COMPANION/publication/v0.1/manuscript/main.tex) and the [chiral drift paper, D23–D40 and Appendix A](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/MEASUREMENT_AND_CHIRAL_DRIFT/v0.1/drift/manuscript.tex). These results discharge several assumptions listed in [the earlier checks](DRIFTCHECKS.md).

**RD-01 is proved for the native equations.** There is one coefficient ball for the positive aligned and two conjugate chiral profiles over 0 ≤ h ≤ 1/4. The profiles solve the equations on the regular domain. The radius is qualitative. The existence proof includes the endpoints and gives no attraction claim.

**DRIFT-01 and RD-02 are proved on the selected branches.** The native equations determine the cubic coefficient and rule out the quartic term, with a uniform fifth-order error bound on the centered plane. The aligned response and chiral rate have the same local zeros and signs. Their ratio extends analytically across all three equality lines. The direct existence and comparison result is `D1.local_correspondence` in [D1Correspondence](TriOctagon/D1Correspondence.lean).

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

## Recovering the actual coefficient

[D1Signs](TriOctagon/D1Signs.lean) separates one scalar limit as `RayInput`. The earlier [TwistBalance](TriOctagon/TwistBalance.lean) checks the algebra after substituting the published first and second jets. The following proofs derive those coefficients directly for the selected solution and supply the scalar limit.

1. [D1Taylor](TriOctagon/D1Taylor.lean) defines `J` by a polynomial of degree three plus t⁴ times an analytic remainder. These are ordinary series coefficients. Products, comparisons of coefficients and substitutions retain the remainder. [D1KickTaylor](TriOctagon/D1KickTaylor.lean) derives the expansion of E(h,t) from its derivative at zero and the doubling identity E(h,2t) = 2E(h,t) − h E(h,t)². The real quadratic coefficient is h/2 and the imaginary cubic coefficient is −h²/6.
2. [D1Kinematics](TriOctagon/D1Kinematics.lean) expands the normalized pair sine and prestage rotation. [D1Wave](TriOctagon/D1Wave.lean) uses reflection on the ray, the phase gauge and the vanishing lower rate terms to obtain the shape of the first two state jets. The reference has unit entries in this chart. The real corrections are (u,0,−u) and (a,b,a), the imaginary corrections (v,−2v,v) and (f,0,−f).
3. [D1Forcing](TriOctagon/D1Forcing.lean) uses the actual prestage kicks. If Dᵢ = dᵢ − ν then ΣDᵢ = −3ν. The first two D coefficients have patterns (l,−2l,l) and (m,0,−m). The resulting equations are (10−3h)l = −3v and (10−3h)m = −3(f−uv).
4. [D1Rows](TriOctagon/D1Rows.lean) extracts the independent equations from the complex residual. [D1Eliminate](TriOctagon/D1Eliminate.lean) proves uniqueness for these seven scalar equations and recovers DA2 and DA3 as rational functions of h and √3.
5. [D1Ray](TriOctagon/D1Ray.lean) proves the exact balance Σ|wᵢ|² Im E(h,Dᵢ) = 0, including h = 0. The cubic kick sum equals −3ν₃. This removes the need to evaluate third-order state corrections. The theorem `actual_jets` proves DA2, DA3 and the rate in D36. The theorem `actual_limit` divides the resulting ray coefficient by two because A(−t,0,t) = 2t³.

The explicit value, including both endpoints, is

    S(h,0) = cD(h) = √3 (33h² − 240h + 688) / [6 (1 − 3h)³].

This identifies the scalar from the exact implicit branch. The independent third-order state coefficients in DA4 and the separate interval certificates for finite roots lie outside this proof.

## Uniform estimates and interpretation

[D1Uniform](TriOctagon/D1Uniform.lean) obtains one bound for the Hessian of S near the compact line of references. Two applications of the mean-value inequality along the coefficient displacement give `uniform_drift`. For sufficiently small centered x, the same K > 0 works throughout the closed step interval.

    |S(h,x) − cD(h)| ≤ K ‖x‖∞²
    |ν(h,x) − cD(h) A(x)| ≤ 8 K ‖x‖∞⁵

[D1Correspondence](TriOctagon/D1Correspondence.lean) combines the exact limit with the analytic quotient in `local_correspondence`. The selected positive chiral rate and aligned normalized response both equal A(x) times positive analytic factors. Each factor is invariant under all three transpositions, including on their fixed sets. The ratio at x = 0 is cD(h)/aC(h) by `leading_ratio`. Conjugation gives the opposite advance at the same coefficients.

[D1Orders](TriOctagon/D1Orders.lean) specializes the earlier [small-step and nonselection arguments](DRIFTCHECKS.md) to these actual states.

- For fixed sufficiently small distinct centered coefficients, `actual_orders` proves nonzero leading coefficients and the orders h³, 1 and h for raw response, rate and per-update advance. Their remainders have orders h⁴, h and h². At h = 0 the per-update advance and raw response both vanish.
- For h > 0 on this domain, `actual_nonselection` gives the distinct fixed and two conjugate relative equilibria. A function of the single aligned response cannot select all three advances.
- `two_parameters` proves D38 with a simultaneous bound. On x = (−t,0,t), the error in approximating hν by (688√3/3)ht³ + 1984√3 h²t³ is bounded by K h |t|⁵ + L h³ |t|³ for fixed positive constants K and L. The proof supplies existence of a common radius and bounds. It makes no assertion of a physical time scale or of global continuation.
