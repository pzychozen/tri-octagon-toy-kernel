# Conditional sources and mechanical work

[GM01, E1 and E9–E12](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM01/GRAVITY_AND_MAGNETISM.md) · [GM02 §5.4](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM02/GM02_DERIVATIONS.md)

Run `lake build TriOctagon.Forces TriOctagon.Ordering` from `lean`. The first target also builds `TriOctagon.MomentLaw`.

## GM01 · COND-03

[MomentLaw.lean](TriOctagon/MomentLaw.lean) assumes the dictionary $m=m_0+\alpha I$ and $\boldsymbol\mu=\kappa R W$. All proper poses are included because the argument needs only a linear map preserving the dot product. `refinement` gives the squared magnitude in terms of intensity, bilinear readout and cyclic sum. `plane` places the moment perpendicular to the transformed body axis. For $\alpha>0$, `envelope` and `attained` bound the moment and give an equality witness,

$$
|\boldsymbol\mu|\le \frac{|\kappa|}{\alpha}\sqrt{\frac38}(m-m_0).
$$

`preparation` and `reverse` show that complex conjugation preserves mass and reverses the moment. Conjugating exactly one preparation reverses the dipole energy, while conjugating both preserves it. `equal_areas` and `blind` cover both normalized nonconstant Fourier modes at arbitrary nonzero complex amplitude. Their moments vanish despite opposite nonzero cyclic sums.

## GM01 · COND-02

[Forces.lean](TriOctagon/Forces.lean) assumes the single-counted point interaction. `pair_energy` and `external_energy` relate its two forms. `gravity_rate`, `magnetic_rate`, `dipole_force` and `pair_rate` differentiate along arbitrary differentiable separation paths away from collision. `torque` treats an instantaneous rotation with velocity $\omega\times\boldsymbol\mu$. The coefficient $C$ stands for $\mu_0/(4\pi)$.

`Motion` takes positive constant masses, frozen source values, a set of interacting pairs, and the position and momentum equations as hypotheses. Choose one ordering per pair. `exchange_power` cancels the work at both ends of every edge against the potential rate. `mechanical_rate` and `conserved` give constant kinetic plus interaction energy over a collision-free interval. Rotation is constrained in this result. The file does not include rigid-body spin energy, a finite-size error bound or a derivation from the native update.

## GM02 · GM02-07

[Ordering.lean](TriOctagon/Ordering.lean) uses the [gravity](TriOctagon/GravityBox.lean) and [Fourier](TriOctagon/FourierBox.lean) branch bounds. `equal_branch` uses uniqueness and exchange symmetry. `split_work` divides the work equally for equal projected loads. `first_order_work` bounds the deviation from the linear response using a load bound and a Lipschitz estimate. `gravity_leading` and `fourier_leading` specialize it to

$$
|s-(1+\gamma(1+\zeta))|\le 4\gamma^2,\qquad
|s-(1-t\,\Delta U_F(1)/4)|\le \tfrac{37}{240}\tfrac{73}{2880}t^2.
$$

Here $t\in[0,1]$ scales both loads from zero to an admitted pair in the Fourier rectangle. `gravity_order` proves $s>1$ for positive gravity load on its own branch. `angular_gap` and `response_order` give $s_{\rm transverse}<s_{\rm parallel}$ and $s_{\rm transverse}<1$ for the matched Fourier preparations with $0\le a\le1/4$ and $0<b\le10^6$. These inequalities apply inside the certified boxes.
