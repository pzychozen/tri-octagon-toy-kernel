# A common analytic neighborhood for the native phase response

[Paper F, Theorem 8 and (61)](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_F/PAPER_F_PUBLICATION_v0.2.md#L673) and [Supplement F, H0–H6](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/supplements/supplement_f_transverse_theorem_chain/TRIOCTAGON_LANE1_SUPPLEMENT_F_TRANSVERSE_THEOREM_CHAIN_SOURCE_PACKET_v0.1.md#L9) distinguish finite Taylor coefficients from the Taylor coefficients of an actual limit. The proofs in `TriOctagon.PhaseScale` bridge them directly for the equal-well native recurrence. They use the physical seed \(1+ihq(\phi)\) and apply synchronization after the amplitude and graph step.

## What converges

Write \(a=1-3g\), \(r=a-2\epsilon\), \(b=a(1-9\lambda)\). Assume \(0<r<a<1\). For any compact set of real strengths with \(0<b<1\), [`compact_band`](TriOctagon/PhaseScaleUniform.lean) supplies one positive seed radius for all \(\phi\) and all those strengths. Each positive seed below that radius gives nonzero chirality at every update. Its Euclidean unit vector converges to a unit vector in the sum-zero plane. [`Tube.oriented`](TriOctagon/PhaseScaleLaw.lean) proves that the positive denominator selects the principal oriented branch.

[`phase_law`](TriOctagon/PhaseScaleLaw.lean) gives a single \(R>0\), an analytic scalar \(K\), and a jointly analytic limiting angle \(F_\phi\) on the complex bidisk about zero. For real \(|h|,|\lambda|<R\),

\[
|F_\phi(h,\lambda)-h^4\sin(6\phi)K(\lambda)|\le (2/R)^6 |h|^6.
\]

For complex \(|\lambda|<R\),

\[
|K(\lambda)-K(0)-\lambda K'(0)|\le (2/R)^6|\lambda|^2.
\]

The two exact coefficients are [`constantTerm` and `Angular.slope`](TriOctagon/AngularSystem.lean). The physical angle is recovered for \(h>0\). The analytic extension at zero assigns no direction to zero chirality.

## Why the common factor is removable

[The chart](TriOctagon/PhaseScale.lean) represents the channels up to a common rotation as \(1+A_i+itv_i\), initially \(A=0,\ t=h,\ v=q(\phi)\). It sends \(t\) to \(bt\). A common phase correction makes the entire \(A=t=0\) slice fixed. The determinant formula for the triple-angle kick and the removable value of \(\sin(x)/x\) avoid division by \(t\). [`Tube.real_path`](TriOctagon/PhaseScaleMatch.lean) identifies each real iterate with the native one up to that rotation.

[`stable`](TriOctagon/PhaseScaleBound.lean) contracts \((A,t)\), while the drift in \(v\) is summable. [`uniform_disk`](TriOctagon/PhaseScaleDisk.lean) uses compactness of the seed frame and strength set. [Uniform convergence](TriOctagon/PhaseScaleWindow.lean) in the seed supremum norm and [Cauchy evaluation](TriOctagon/PhaseScaleAnalytic.lean) yield joint analyticity. [`finite_factor`](TriOctagon/PhaseScaleFactor.lean) retains the full sine factor without dividing by it, including on symmetry axes. [The joint estimates](TriOctagon/PhaseScaleJoint.lean) use parity and iterated Schwarz bounds.

This argument bypasses full linearization of the ambient map. It requires no nonresonance hypothesis for this observable and makes no claim about ambient linearizability, global attraction or the size of a historical seed.
