# Paper F · Signed channel angle

[The normalized quotient](ANGLE_RATIO.md) now has a lower bound on its denominator and locally convergent derivatives under explicit scaled chart estimates.

[Paper F v0.2](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_F/PAPER_F_PUBLICATION_v0.2.md) uses h for the seed amplitude and n for the update count. All results here are in `TriOctagon.Angular`. Run `lake build TriOctagon.AngularChart` to check this chain.

## F-01 · Finite time

[FiniteAngle](TriOctagon/FiniteAngle.lean) proves equation (28) for the actual three-site `Native.step` with unit wells, phase strength zero and seed e + ihq(φ). For every real ε and g with a = 1 − 3g > 0 and each fixed φ and n,

    ψₙ(h,φ) = κₙ h⁴ sin(6φ) + O(h⁶).

`positive_projection` proves positivity of the denominator for sufficiently small positive h. This selects the signed local arctangent in (19). The direction at the zero seed has no geometric meaning. `finite_angle` proves the remainder as h approaches zero. Neither the radius nor the error constant here is claimed uniform in n.

A way of obtaining the coefficient without assuming the Taylor ansatz is to keep six exact functions of t = h². Write S = sin(3φ) and s = √6(q² − e/3) componentwise. The lifted state has components

    Re Ω = C e + X t s + E S t² q
    Im Ω = h (A q + D S t e + R S t² s).

- [AngularFrame](TriOctagon/AngularFrame.lean) verifies the cubic, the plane identities, the multiplication table and the oriented projections for the explicit q in (6)–(7).
- [AngularLift](TriOctagon/AngularLift.lean) proves `orbit` by an exact polynomial update of those six functions. There is no division by S or cos(3φ). The lift therefore also works on symmetry axes where the basis degenerates.
- [AngularProjection](TriOctagon/AngularProjection.lean) proves `numerator`, `denominator`, `exact_angle` and `recurrence`. For K = CR − XD the numerator is √3 h⁵ K sin(6φ)/2. After removing √3 h, the denominator at zero is aⁿ. Evaluating the lift at t = 0 yields C = 1 and exactly the X, D, E and R subsystem of (31), hence κₙ = (R − XD)/(2aⁿ) there.

## F-02 · What survives the update limit

The coefficient limit at zero phase strength follows from the finite proof above. At nonzero phase strength the calculation assumes the first variation from (54). A separate analytic argument is required to identify a limit of angle coefficients with the coefficient of a limiting angle.

- [AngularSystem](TriOctagon/AngularSystem.lean) changes the second and fourth coordinates of (53) by the factor 1/√6. The resulting vector is (A⁴, A²X/√6, X², (E+AD)/√6). `system` and `increment` prove the exact update and angle increment from (31). `left_inverse` solves the triangular resolvent equation. `historical` verifies all four rational entries of (56), including the derivative 34494041501/849664304944.
- [AngularDecay](TriOctagon/AngularDecay.lean) proves decay of the triangular recurrence even with a forcing term tending to zero. [AngularLimit](TriOctagon/AngularLimit.lean) telescopes the sums. For 0 < r = a − 2ε < a < 1, `coefficient_limit` proves convergence of κₙ to ℓR₀z₀. `variation_limit` proves convergence of the first variations to (ℓₛT₀R₀ + ℓR₀PₛT₀R₀)z₀ given the two evolution laws and initial zeros in `Variation`. These proofs allow repeated decay rates.
- [AngularExchange](TriOctagon/AngularExchange.lean) proves `fourth` for the fourth derivative in h and `perturbation` for the first derivative in phase strength. Both require locally uniform convergence of holomorphic families on common complex neighborhoods in their respective variables. The latter conclusion includes an O(|λ|²) remainder. Pointwise convergence on the real axis alone would be insufficient.
- [AngularMajorant](TriOctagon/AngularMajorant.lean) and [AngularChart](TriOctagon/AngularChart.lean) prove the high-degree denominator bound (D1), the uniform low-degree bound for a finite continuous family on a nonresonant compact set, (D2), the arithmetic in (D3), and uniform convergence plus the conjugacy equation for the normalized iterates. `Chart` lists the transformed-map estimates used for that last argument. Its d is N + 1.

### What remains for the full limiting-angle theorem

The source's phase-step derivation of (54), construction and uniform invertibility of the normalizing charts for the specific five-coordinate map, and control of the normalized angular denominator through all updates remain to be connected. The holomorphic convergence premises for the angles and their coefficients have not been derived from those chart estimates here. The exact rational slope checks the formula under those premises. It does not by itself establish the full joint expansion (61).
