# Raw coherence and phase returns

Run `lake build TriOctagon.Coherence` from this directory. The proofs are in
[Coherence.lean](TriOctagon/Coherence.lean), namespace `TriOctagon.Coherence`.

The source is [RET §§2–3, Theorem 1 and Corollary 1](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/COHERENCE_RETURNS_AND_PHASE_REMAINDER_BOUNDS/publication/v0.1/manuscript/main.tex#L50-L86).
The [NRG native equations](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/response.tex#L14-L28)
and [PHASE conventions](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PHASE_RECONSTRUCTION_AND_STATIONARY_SUPPORT_AXES/publication/v0.1/manuscript/setting.tex)
use the same simultaneous prestage. RET studies three channels. NRG takes
3q sites and period-three coefficients. These algebraic arguments apply
to any fixed real coefficients and ring order in [Native](TriOctagon/Native.lean).

* `raw` stores H(x)ᵢⱼ = xᵢ conjugate(xⱼ). `diagonal` gives |xᵢ|².
  `raw_iff` proves that equality with H(x) for x ≠ 0 is equivalent to one
  unique common multiplier c of modulus one. `recover_at` recovers c as
  yⱼ/xⱼ at any nonzero pivot. At x = 0 the only state with equal coherence
  is zero, and every unit multiplier preserves it.
* `Regular` requires all prestage entries to be nonzero at updates
  0 through p − 1. `autonomous` and `regular_autonomous` show that equal
  input matrices give equal output matrices through that block.
  [Symmetry.step_rotate](TriOctagon/Symmetry.lean) supplies the equivariance.
  A zero prestage can break it under the prescribed argument at zero.
* `regular_return_iff` proves the return criterion and its continuation.
  After a regular return, the state at mp + r is cᵐ times the state at r
  for 0 ≤ r < p. Every repeated block remains regular. Only the initial
  p updates need a regularity hypothesis.
* For p the minimal positive coherence period, `full_return_iff` proves
  the state returns at t precisely when p divides t and c^(t/p) = 1.

The proofs neither assume nor establish the existence of a nontrivial
return. The quantitative sector exclusions, phase-angle bounds, retained
coordinate dynamics and spatial interpretation require additional results.
