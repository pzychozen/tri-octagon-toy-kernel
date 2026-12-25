# Paper F · What the phase step changes

[Paper F §12 and Appendix B](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_F/PAPER_F_PUBLICATION_v0.2.md#L534) and [Supplement F §§16–17](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/supplements/supplement_f_transverse_theorem_chain/TRIOCTAGON_LANE1_SUPPLEMENT_F_TRANSVERSE_THEOREM_CHAIN_SOURCE_PACKET_v0.1.md#L569) concern the signed angle from [the channel cross product](ANGULAR.md). These results are in `TriOctagon.PhaseResponse`. Check both branches with `lake build TriOctagon.PhaseAngle TriOctagon.PhaseVariation`.

## One insertion in the native orbit

Set a = 1 − 3g. For every fixed n ≥ 0 and a ≠ 0, take n native updates at λ = 0 from the seed 1 + ihq(φ), then **one** native update at strength λ. Write ψ for its channel angle. [PhaseAngle](TriOctagon/PhaseAngle.lean) proves in `native_insertion` that

    lim (h → 0, h ≠ 0) h⁻⁴ ∂λψ|₀ = ℓₛ(T zₙ) sin(6φ).

Here zₙ uses the scaled coordinates of AngularSystem. In particular `first_step` gives (εa²/4 + 47a⁴/32) sin(6φ) for the first update. This extracts the linear coefficient of (51) with a specified order of operations. It needs no attraction hypothesis. It covers symmetry axes too.

- [PhaseTrace](TriOctagon/PhaseTrace.lean) proves the third and fifth difference powers and the isolated phase-vector coefficient 243/160. [PhasePowers](TriOctagon/PhasePowers.lean) reduces the actual after-amplitude expressions (48) and the three force orders in the q, s basis.
- [PhaseRemainder](TriOctagon/PhaseRemainder.lean) retains real powers through h⁴ and imaginary powers through h⁵ with locally bounded coefficients on remainders of orders h⁶ and h⁷. [PhaseOrbit](TriOctagon/PhaseOrbit.lean) derives this expansion in `shape` for every finite unsynchronized orbit. The six common coefficients M, Uₛ, U₀, B, P, Q have been retained throughout the expansion.
- [PhaseUnit](TriOctagon/PhaseUnit.lean) computes the harmonic-three sine from normalized complex components. This avoids branch choices for the argument. [PhaseNative](TriOctagon/PhaseNative.lean) proves `sync_derivative` and `native_response` for the simultaneous native kick. [PhaseIncrement](TriOctagon/PhaseIncrement.lean) gives the resulting coefficients (49)–(50) and the two rows of (54) in `phase_rows` and `angle_row`.
- [PhaseMeasure](TriOctagon/PhaseMeasure.lean) proves the derivative of each signed projection, including both terms from the product rule. The derivative of the leading denominator contributes to the angle. This is how the coefficient 47/32 arises for the actual one-step observable at ε = g = 0.

## Accumulating the coefficient changes

[PhaseTransport](TriOctagon/PhaseTransport.lean) proves `pushed` and `displaced` for the derivative of the amplitude recurrence. The post-amplitude insertion is added at each update. The resulting recurrence satisfies `Angular.Variation` by `variation` and converges for 0 < a − 2ε < a < 1. At a = 2/5, ε = 1/20, `historical_limit` gives 34494041501/849664304944.

[PhaseVariation](TriOctagon/PhaseVariation.lean) differentiates an explicit finite coefficient path. The path retains only the linear correction at each insertion, which suffices for its first derivative. `derivative` and `phase_limit` identify this derivative and its update limit. The path does not prescribe higher powers of λ in the native dynamics.

The one-insertion theorem and the coefficient recurrence have different scopes. By themselves they leave open the transport of all earlier insertions by the native state. The analytic exchange in `exchange` is conditional on matching finite coefficients and derivatives, holomorphy and locally uniform convergence on a common complex neighborhood. Establishing these hypotheses for the full maps, including the scaled chart and the angular denominator, is separate from checking (54). No claim about finite-amplitude basin selection follows from this calculation.

[Full finite response](PHASEFINITE.md) propagates all insertions directly. [The limiting-angle proof](PHASEUNIFORM.md) then derives the analytic estimates from the native update and keeps the exact sine factor on the symmetry axes.
