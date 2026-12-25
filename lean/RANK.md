# Instantaneous staged measurements (PAIR-I-03)

[Paper I, observation and exceptional strata](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/PAIRED_GAP_GEOMETRY_OBSERVATION/publication/v0.1.1/observation.tex#L86) · [Lean source](TriOctagon/StagedRank.lean) · namespace `TriOctagon.StagedRank`

The input is six real coordinates grouped as two triples `x,y`. The reduced complete record is

\[
(I,\chi)=(x\cdot x+y\cdot y,\, x\times y),\qquad
(z_s,\chi)=\left(\frac{b\sqrt I}{1+\sqrt I},\,\chi\right).
\]

The clock and configuration are fixed. The paper assumes noiseless access to the full chirality vector, directly or through a known invertible calibration and a complete frame. This file starts at the reduced record. It does not construct the additional calibrated copies or infer chirality from a blend alone.

- `differential` identifies the Fréchet derivative of `observed f` with the explicit linear map `D` when `f` is differentiable at \(I\). The identity scalar gives the polynomial record. `derivative_scalar` and `scalar_recovery` cover the staged scalar and recovery of \(\sqrt I\) when \(b\ne0\).
- `defect_eq` resolves \(I^2-4|\chi|^2\) into the squared norm difference and four times the squared dot product. `rank_split` decomposes the image dimension via projection onto the three chirality coordinates.
- `staged_rank` gives image dimension four and derivative kernel dimension two for \(b\ne0,\ \chi\ne0,\ I>2|\chi|\). `invisible` verifies the two tangent directions \((-y,x)\) and \((\chi\times x,\chi\times y)\). `kernel_directions` proves their independence by the positive Gram determinant.
- `exceptional` gives rank three at nonzero collinearity or maximal chirality with \(b\ne0\). `blind_all` gives ranks three, two and zero for the chirality-only case \(b=0\). `origin` handles the polynomial differential at zero. `origin_nondiff` proves the nonzero-gain raw stage fails differentiability there.

The dimension statement concerns the tangent kernel. A manifold chart for the local fibre would require a further constant-rank argument. No theorem here asserts global identifiability, recurrence symmetry or persistence across time.

Run `lake build TriOctagon.StagedRank` from the Lean directory.
