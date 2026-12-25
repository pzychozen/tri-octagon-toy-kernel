# Reconstructing phase and interpreting the three bearings

Run `lake build TriOctagon.Overlap` from the Lean directory. The three
modules use `TriOctagon.Bearings` and the [PHASE article's domain](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PHASE_RECONSTRUCTION_AND_STATIONARY_SUPPORT_AXES/publication/v0.1/manuscript/setting.tex).
Indices 0, 1, 2 correspond to A, B, C. Ordinary phase lifts must fit
together in one interval of width π/12. Every component amplitude belongs
to [9/10, 11/10].

## PHASE-03 and PHASE-04

[Bearings.lean](TriOctagon/Bearings.lean) starts from [the prescribed frame](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PHASE_RECONSTRUCTION_AND_STATIONARY_SUPPORT_AXES/publication/v0.1/manuscript/spatial.tex)
and checks the odd-indexed support rays. `support_sign`, `centre_offset`
and `same_line` prove that the line through each panel centre in its normal
direction coincides with the corresponding support through the centroid.
Their directed signs are opposite. `affine_axes` proves equality of the
two Rodrigues actions on every point when the angle changes sign.
`decode_rotation` and `positioned_endpoint` give the rotation of the free
vector and its based endpoint for every complex input, including zero.

[The universal rotation question](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PHASE_RECONSTRUCTION_AND_STATIONARY_SUPPORT_AXES/publication/v0.1/manuscript/rotation.tex) fixes all three labels.
`Proper` uses real linear automorphisms preserving dot product and signed
volume. `universal_rotation` proves one such map can implement rephasing
for every admitted state exactly at whole turns. In addition to the
article's unit-tangent test, this proof uses the all-i state. A universal
map must act consistently on both inputs, so the mixed triple of two
tangents and the vertical vector must retain its signed volume. That rules
out a common half-turn. An individual triple can have more symmetry.

## PHASE-01 and PHASE-02

[Reconstruction.lean](TriOctagon/Reconstruction.lean) formalizes
[the reconstruction](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PHASE_RECONSTRUCTION_AND_STATIONARY_SUPPORT_AXES/publication/v0.1/manuscript/reconstruction.tex). `keep` records three squared
amplitudes and the two imaginary parts of conjugate(x₀) times x₁ and x₂.
`retained` is their actual joint image. `positive_pair` and
`positive_root` justify the positive square roots in the representative.
`phaseChart` proves a homeomorphism between retained data × unit circle
and admitted states. Its inverse reads x₀/|x₀| along with the five data.
`lifted_update` and `history` compute the closed update by applying the
actual native map to the canonical representative, then extracting its
five numbers and anchor. The accumulated product reconstructs every iterate.

[Overlap.lean](TriOctagon/Overlap.lean) checks [the correction](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PHASE_RECONSTRUCTION_AND_STATIONARY_SUPPORT_AXES/publication/v0.1/manuscript/overlap.tex).
`overlap_retained` and `overlap_factor` use the conjugate of the current
state first. `branch_resolved` proves equality of principal angles as
real values. Both factors have positive real part. `witness_negative`
uses an alternative to the [derivative witness](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PHASE_RECONSTRUCTION_AND_STATIONARY_SUPPORT_AXES/publication/v0.1/manuscript/witness.tex).
Start at (1, exp(iπ/12), exp(iπ/12)). If the output phases fit a strictly
narrower interval, both relative angles to channel 0 fall strictly below
π/12. The two corresponding terms of the representative overlap have
negative imaginary parts. The anchor term is real, so cancellation is
impossible.

The specializations `phase_history`, `phase_overlap` and `phase_nonidentity`
use ε = 1/10, g = 1/60, λ = 1/300 and the three supplied wells.
`ChartHyp` exposes the inherited assumptions of domain invariance and
nonzero prestages. `PhaseInputs` also requires the output lifts to fit a
nested interval of width at most (1 − 3√2/200) times the input width.
These premises are explicit in the statements. The chart and spatial
classification need neither the dynamical assumptions nor convergence.
The [invariant interval proof](ARC.md) now supplies both sets of premises
at that tuple, leaving only the initial membership assumption for the history.
The modules do not prove the appendix derivative, infinite tail estimates
or any material motion of the support lines.
