# Paper F · Shared phase strength through the full native orbit

[Equations (54)–(56)](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_F/PAPER_F_PUBLICATION_v0.2.md#L600) concern changing λ **on every update**. This extends the [single insertion](PHASERESPONSE.md) proof. All declarations below use `TriOctagon.PhaseResponse`. The direct build target is `lake build TriOctagon.PhaseJoint`.

## What follows directly from the native map

For angle ψₙ(h,λ) of the channel cross product after n native updates from the seed 1 + ihq(φ), set a = 1 − 3g. For every fixed n and a ≠ 0, Lean proves

    lim h⁻⁴ ψₙ(h,0)           = κₙ sin(6φ)
    lim h⁻⁴ ∂λψₙ(h,λ) at λ=0 = shiftₙ sin(6φ)

where both limits take h → 0 through nonzero real values. Under 0 < a − 2ε < a < 1, the second sequence tends as n → ∞ to the rational slope in (55) times sin(6φ). The proof uses no analytic chart or exchange assumption in this order. At the historical point the slope is 34494041501/849664304944.

- [PhaseModes](TriOctagon/PhaseModes.lean) and [PhaseAmplitude](TriOctagon/PhaseAmplitude.lean) prove that the prestage preserves the ungauged expansion with bounded remainders. All common coefficients participate.
- [PhaseBlend](TriOctagon/PhaseBlend.lean) and [PhaseDifferential](TriOctagon/PhaseDifferential.lean) exploit the exact cubic degree. For F(l) the prestage at x + ly, its derivative at zero is 2(F(1) − F(−1))/3 − (F(2) − F(−2))/12. This identity holds for both the actual state and the amplitude coefficients, with zero discretization error. At zero strength the derivative through the sync adds the simultaneous phase insertion to the incoming tangent.
- [PhasePath](TriOctagon/PhasePath.lean) proves `native_path` and `velocity_shape` for the resulting n-step derivative. The nonzero prestages are derived near h = 0 at each finite horizon. That neighborhood may depend on n.
- [PhaseFinite](TriOctagon/PhaseFinite.lean) differentiates the two actual projections and angle. Its `finite_response` and `iterated_limit` give the second limit above and its time limit. [PhaseCoefficient](TriOctagon/PhaseCoefficient.lean) supplies `base_response` for the first and `fourth_ratio` to recover the holomorphic Taylor coefficient from a real punctured limit.

## What permits a change in the order of limits

[PhaseSlice](TriOctagon/PhaseSlice.lean) uses a compact complex seed set K containing an open neighborhood V of zero. The parameter domain U is also open and contains zero. [PhaseJoint](TriOctagon/PhaseJoint.lean) assumes finite angle extensions that are holomorphic in h on V and holomorphic in λ on U as maps into the continuous functions on K with the supremum norm. The extensions must agree locally with the real native angles for each n. They must converge locally uniformly on U in that norm.

Under precisely these hypotheses, `limit_coefficient` proves the h⁴ Taylor coefficient of the **limiting angle** has value at λ = 0 and derivative there given by (55), both multiplied by sin(6φ), with an O(|λ|²) remainder. Neither coefficient matching nor convergence of derivatives is a premise. The factor sin(6φ) stays in the statement so the symmetry axes need no division.

The outstanding part of F-02 and ATLAS-F-01 is the common analytic control in [Appendix D](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_F/PAPER_F_PUBLICATION_v0.2.md#L789). Constructing the specific normalizing charts and proving the scaled remainder estimates are separate from the finite recurrence and analytic exchange.

## From normalized components to the limiting angle

[PhaseArctan](TriOctagon/PhaseArctan.lean) and [PhaseQuotient](TriOctagon/PhaseQuotient.lean) replace convergence of the angles with the [scaled component estimates](ANGLE_RATIO.md). Check the complete chain with `lake build TriOctagon.PhaseQuotient`.

For normalized numerator and denominator approximants, `scaled_exchange` uses the uniform bounds |N| ≤ 1/4 and |D − 1| ≤ 1/4 on their limits, with both errors at most M qⁿ for 0 ≤ q < 1. Here M ≤ 1/8 is a sufficient stronger bound. It keeps the complex quotients in the closed disk of radius 3/4 where the arctangent branch is holomorphic and uniformly continuous. Lean constructs the angle limit there, proves uniform convergence and identifies its fourth coefficient as above.

This version requires the bounds on the same U × K, holomorphic numerator and denominator slices on V, finite arctangent maps holomorphic in λ into the continuous functions on K, and local agreement of the real quotients with the native signed projections. These conditions still require proof for the particular normalizing charts. No matching of Taylor coefficients is assumed.
