# From tangent coordinates to an axial readout

## Six free coordinates on three labelled planes

[Attachment.lean](TriOctagon/Attachment.lean) relates [Paper B §§3–6](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_B/publication/v0.1.2/paper_B_final.tex#L224) and [Atlas 04](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_04_face_state_chirality/TRIOCTAGON_ATLAS_04_FACE_STATE_CHIRALITY_SOURCE_PACKET_v0.1.md#L69) to the existing [shell transport](TriOctagon/Transport.lean) and [native update](TriOctagon/Native.lean). The namespace is `TriOctagon.Attachment`.

* `coordinates`, `dimensions`, `inner_sum` and `embed_read` give a real-linear isometry onto the tangent subspace. Its six coordinates occupy nine ambient entries subject to one normal constraint per face. A general ambient vector round-trips precisely when those constraints hold.
* `quarter_turn` identifies multiplication by i with nᵢ × v in the adopted outward orientation. `quarter_twice` gives −v on that plane. `area_compatible`, `transport_inner`, `transport_commutes` and `transport_onto` check the corresponding signed form, metric, complex structure and surjectivity under zero-relative-phase matching.
* `pre_identity` compares the native prestage with a face formula using both transported neighbor differences. `turn_identity` gives the rotation cos(δ)v + sin(δ)(nᵢ × v). `step_identity`, `conjugacy` and `iterates` establish agreement for the deterministic update, including zero prestage entries under the native Arg₀ convention.

The argument assumes the prescribed orientation and matched transport on free vectors. It does not clip endpoints to material octagons or derive a seam law.

## Which triple transforms as an axial vector?

[Equivariance.lean](TriOctagon/Equivariance.lean) uses `TriOctagon.Equivariance`. The oriented pair values are C = (A_BC, A_CA, A_AB). The proofs follow [Paper B §§6–8](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_B/publication/v0.1.2/paper_B_final.tex#L283) and [Paper G, Attachment, reconstruction and symmetry](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex#L87). P cycles the channels, S swaps A and C, R is a positive third-turn, and H and V are the horizontal and vertical spatial mirrors.

| Operation | State | Raw C | W = TC | Γ = sum C |
| --- | --- | --- | --- | --- |
| Rotate the shell | Pz | PC | RW | Γ |
| Horizontal mirror | conj z | −C | −HW | −Γ |
| Vertical mirror | −S conj z | SC | −VW | Γ |
| Relabel A and C only | Sz | −SC | | −Γ |

`generator_vectors`, `generator_pairs`, `channel_swap` and `all_words` distinguish spatial parity from channel parity. `passive_frame` retains the relative phase factor when the coordinates change. `cartesian_failure` checks the explicit (0,1,i) counterexample to treating C as ambient Cartesian coordinates.

`columns` shows that T uses the actual three shell tangents. `gram_matrix`, `kernel`, `rank_two`, `reconstruct_all` and `readouts` establish the matrix identity, common-line kernel, rank, recovery of arbitrary channel triples from W and Γ, and agreement with the existing readout. `unique_attachment` quantifies over **all real-linear maps** from triples to triples. The three generators intertwine precisely for L = rT with unique real r. The mirrors restrict the B column to the x-axis, and rotation determines the other two. This leaves the scale free and makes no uniqueness claim about nonlinear functions of the state.

## Native intensity at each channel

[Budget.lean](TriOctagon/Budget.lean) uses `TriOctagon.Budget` and follows [the native component and total balances](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_INTENSITY_AND_CONDITIONAL_CARRIER_CROSSINGS/publication/v0.1/manuscript/native.tex#L37). Let sᵢ = |zᵢ|², Dᵢⱼ = |zᵢ−zⱼ|² and b = pre(z)−z before the phase kicks. For arbitrary real coefficients, `component` gives the real pair-product balance. `component_exchange` writes it as

```text
Δsᵢ = −∑ⱼ Jᵢⱼ + 2εsᵢ(kᵢ−sᵢ) − g∑ⱼ Dᵢⱼ + |bᵢ|²,    Jᵢⱼ = g(sᵢ−sⱼ).
```

Both sums run over the two other channels. `exchange_antisymmetric` explains cancellation. `total` counts each mismatch once with coefficient −2g. `increment_square` retains the mixed term and `lap_square` gives ‖Lz‖² = 3∑ᵢ<ⱼ Dᵢⱼ. `circulation` and `distinct_from_area` show why the algebraic exchange choice has neither uniqueness from divergence alone nor equality with signed area. There is no added carrier, current measurement, external recipient or physical timestep in these identities.
