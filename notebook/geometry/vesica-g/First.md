# Certified first visits

See the formal statements in [VesicaMiss](../lean/modules/VesicaMiss.lean) and [VesicaFirst](../lean/modules/VesicaFirst.lean).
`TriOctagon.VesicaFirst.certified` combines strict recognition, exclusion
of every earlier tick, and convergence for the same selected z throughout
|μ − 1/200| ≤ 2⁻¹⁴²⁴.

* For the Fourier launch, ticks 0 through 196 fail the test, and tick 197
  passes.
* For the midpoint launch (2x + x₁)/√5, ticks 0 through 197 fail the test,
  and tick 198 passes. Site indices start at zero.

In both cases, just the fifth coordinate of the gauge projection excludes
all prior states. The anchors are nonzero throughout these checks.
`VesicaMiss` computes an interval for the fifth coordinate directly from
each native state box and compares it by integer multiplication to the
original strict bounds. It also checks every native prestage used in moving
to the next state. `VesicaFirst` connects this Boolean check to the real
model by induction.

These earliest visits use the original strict U+ box. The proofs of eventual
convergence use separate, narrower estimates at later updates.
