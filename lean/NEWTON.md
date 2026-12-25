# Newton potentials on the whole source region

The proof in [NewtonInverse.lean](TriOctagon/NewtonInverse.lean) discharges the scalar premise recorded in [Static fields](STATICFIELD.md). The mathematical model follows [GM01 E1a–E8](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM01/GRAVITY_AND_MAGNETISM.md#L193) and [the manuscript](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/02_fields.tex#L23). The namespace is `TriOctagon.NewtonProof`.

## What is proved

For any real smooth compactly supported density \(f\) in three-dimensional coordinate Lebesgue volume,

\[
Nf(x)=\int\frac{f(u)}{|x-u|}\,du,\qquad
\Delta Nf=-4\pi f,\qquad \partial_i Nf=N(\partial_i f).
\]

The norm in the kernel is Euclidean. The integrand value at the single singular point has no effect. The identities hold pointwise, including in the support.

* [NewtonSmooth](TriOctagon/NewtonSmooth.lean) proves local integrability by comparison with the reciprocal coordinate sup norm. Differentiation transfers to the compact smooth factor.
* [NewtonFlux](TriOctagon/NewtonFlux.lean) differentiates the softened kernel \(B_t(y)=(|y|^2+t^2)^{-1/2}\) for \(t>0\). Integrating the derivative of each compact test flux gives \(B_t*\Delta f=-Q_t*f\) with \(Q_t=3t^2/(|y|^2+t^2)^{5/2}\).
* [NewtonMass](TriOctagon/NewtonMass.lean) computes \(\int Q_1=4\pi\) by radial integration. The primitive of \(r^2 Q_1(r)\) is \((r/\sqrt{1+r^2})^3\). The Euclidean and coordinate volume measures agree under the coordinate map.
* [NewtonInverse](TriOctagon/NewtonInverse.lean) rescales \(Q_t\) exactly and uses dominated convergence on both sides as \(t\downarrow0\). `scalarInverse` supplies all four fields of `FrozenFields.ScalarInverse` without analytic assumptions on the operator.
* [NewtonFields](TriOctagon/NewtonFields.lean) proves decay from compact support and applies the existing uniqueness theorems. `gravity_iff` and `magnetic_iff` characterize the smooth decaying solutions of E3 as the E4 and E5 potentials. The mass source and each magnetization component can be any smooth compactly supported real functions. The permeability must be nonzero. `ensemble_iff` applies the characterization to finite sums of the actual translated and posed E2 profiles. The supports may overlap for this field theorem. Pair reduction to E9 still requires separation.

These are static mathematical implications under the added correspondence. The proofs do not derive the mass dictionary, the physical field laws, a time evolution for those fields or equality of passive and inertial mass from native dynamics.
