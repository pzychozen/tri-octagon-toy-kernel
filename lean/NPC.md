# Closed coherence and native energy readouts

The proofs below use `TriOctagon.NPC` and the [fixed domain](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_POTENTIAL_AND_CLOSED_COHERENCE/publication/v0.1/manuscript/finite.tex) of **Native Potential and Closed Coherence**. Channel labels 0, 1 and 2 correspond to 1, 2 and 3 in the manuscript. The exact native parameters are ε = 1/10, g = 1/60, λ = 1/300 and k = (999/1000, 1, 1001/1000). All three radii lie in [9/10, 11/10], with angle lifts in one interval of width π/12. [Arc.lean](TriOctagon/Arc.lean) supplies the proved domain invariance and strictly positive prestage radii.

## NPC-03 · Five coordinates determine every subsequent coherence

[Reconstruction.lean](TriOctagon/Reconstruction.lean) retains the three squared radii and the signed imaginary parts of conjugate(x₀)x₁ and conjugate(x₀)x₂. Its representative fixes the common phase by taking x₀ positive. The omitted phase is free. [RetainedImage.lean](TriOctagon/RetainedImage.lean) proves the [joint span criterion](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_POTENTIAL_AND_CLOSED_COHERENCE/publication/v0.1/manuscript/coordinates.tex#L85) in `joint_span`. The intensities must lie in [81/100, 121/100] and the normalized areas in [−1, 1]. Zero and both principal arcsines must also fit in a **single** interval of width π/12. Separate area bounds alone do not enforce that condition.

[NPC.lean](TriOctagon/NPC.lean) proves the [autonomous update](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_POTENTIAL_AND_CLOSED_COHERENCE/publication/v0.1/manuscript/coordinates.tex#L114).

* `recover_keep` returns H = xx†. `extract_raw` checks the two minus signs needed when extracting the signed areas from the upper triangle of H.
* `act_eq` identifies the real matrix action with the native prestage. `sandwich_raw` gives MHMᵀ, and `advance_keep` applies [the regular harmonic-three update](TriOctagon/ZeroStratum.lean) to yield the native output coherence.
* `autonomous` and `retained_closed` identify this formula with stepping the canonical representative and returning to the exact image. `all_steps` extends the result to every natural iterate with nonzero prestages.

## NPC-04 · Which energies survive

[Exact energy retention](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_POTENTIAL_AND_CLOSED_COHERENCE/publication/v0.1/manuscript/retention.tex#L5) is checked in [NPC.lean](TriOctagon/NPC.lean). `retention` recovers all labelled squared edge lengths, the native potential including the onsite term, and the squared norm of the prestage increment. `matched` verifies each edge against the actual shell decoder and transport. `trace_formula` identifies the increment norm with the real trace using N = M − I and S = Re H. The matrix formula also applies to N through the d = 0 case of `sandwich_raw`. These are exact equalities. A quantitative potential descent estimate requires a separate argument.

## NPC-05 · How many extra entries are needed

[Dictionary.lean](TriOctagon/Dictionary.lean) implements the [joint objective](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_POTENTIAL_AND_CLOSED_COHERENCE/publication/v0.1/manuscript/minimum.tex#L12) as `Sufficient`. Equal observations must give equal next observations and identical current values of all three energy readouts. Three labelled intensities are compulsory. Each further entry specifies its omitted site and whether to retain the signed area or real coherence of the other two sites, in increasing order.

* `signed_minimum` proves a minimum of **two** among all six raw entries. The two anchor areas attain it. For a selected single edge, rotating the other two sites together keeps the entry fixed while changing an energy on an incident edge.
* `real_minimum` proves that **all three** real coherences are necessary and sufficient when signed areas are unavailable. With a missing edge, its endpoint phases can be (π/24, π/24) or (π/24, −π/24) around an anchor at zero. The available cosines agree while the omitted edge has zero energy in only one state.

[RealClosure.lean](TriOctagon/RealClosure.lean) proves the real-only upper bound. A two-dimensional minor gives every product of two imaginary entries from the real Gram. `real_fibres` uses one nonzero imaginary entry to fix all signs up to simultaneous conjugation and separately handles the case where every imaginary entry vanishes. `real_closed` and `real_energy` then prove closure and energy retention. Neither lower bound concerns arbitrary encodings or history-dependent observers. The witnesses prove energy loss, leaving the separate question of update closure alone undecided for those smaller dictionaries.

From `lean/` run `lake build TriOctagon.NPC TriOctagon.RetainedImage TriOctagon.RealClosure TriOctagon.Dictionary`.
