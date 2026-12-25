# What GM01 inherits

[GM01 §2](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM01/GRAVITY_AND_MAGNETISM.md#L73) groups three prior results under INH-04. They have different inputs. The proofs below check each inherited mathematical relationship and then test possible identifications. The tests are additional deductions.

Run `lake build TriOctagon.WeightedTriad TriOctagon.RouteDelay TriOctagon.MassHistory`.

## Response on a positive triad

[ScreenedTriad](TriOctagon/ScreenedTriad.lean) and [WeightedTriad](TriOctagon/WeightedTriad.lean) follow the [NRG radius branch](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/response.tex#L99) and [weighted response](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/response.tex#L121) on the three channels used by GM01. For positive \(\epsilon,k\), \(2\epsilon k+3g>0\) and \(\sum_i\kappa_i=0\), `analytic_branch` and `native_branch` give a locally unique analytic solution of the in-phase radius equations for wells \(k_i=k+\eta\kappa_i\), fixed by the full step at every phase gain. Its derivative is

\[
r_i'(0)=\frac{\epsilon\sqrt{k}}{2\epsilon k+3g}\,\kappa_i .
\]

These hypotheses ensure invertibility for this branch calculation. Dynamical stability and larger rings are separate questions. `conjugacy` recovers the phase prestage \(P=R^{-1}H_r R\). `positive`, `form`, `self_adjoint` and `unique_weights` prove the weighted inner product, the edge form and uniqueness up to positive scale when \(g\ne0\). The phase kick follows this prestage. Its composition needs its own balance test. The [interpretation boundaries](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/discussion.tex#L1) leave a spacetime metric and gravitational field interpretation unassigned.

## A travel time and a proposed route

WT declares [two traveling fields and receiving storage](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/05_transport.tex#L44). See the existing [arrival law](TriOctagon/ChannelHistory.lean) and [work account](TriOctagon/DrivenDynamics.lean). [RouteDelay](TriOctagon/RouteDelay.lean) treats the [extra route question](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/09_discussion.tex#L4). For a path with finite variation \(\ell\) and endpoint distance \(d\), `endpoint_bound` gives \(d\le\ell\). In a strictly convex normed space a waypoint outside the segment forces a strict delay increase at the same positive speed.

`detour_detected` and `pulse_iff` test one WT history entry in \(L^2\). A known unit-duration pulse, a nonzero image and gain, and a window ending after \(d/c\) distinguish a strict detour at fixed speed on a positive-duration interval. For \(d>0\), the same pulse at the same gain agrees for a route speed \(v>0\) exactly when \(v=c\ell/d\). This concerns a single channel. Mixing, unknown preparations and arbitrary external observations may lose information. A physical route, volume measure and aperture flux still require a model.

## Which mass histories fit one shell?

[MassHistory](TriOctagon/MassHistory.lean) extends [MassTest](MASSTEST.md) using the [positive four-factor lift and dimensional dictionary](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_MULTIPLICATION_MASS_SHELL/publication/v0.1/manuscript/SRG_MULTIPLICATION_MASS_SHELL_v0.1.tex#L471). At fixed positive \(K,c\), `same_shell` gives a unique lifted shift between two specified positive quadruples exactly when their masses agree. `prescribe` fits any positive mass and any real collinear momentum on the future branch.

Adopt \(m_n=b+aI_n>0\), \(a>0\). For **any prescribed momentum sequence**, `native_criterion` proves there is a matching sequence on one lifted orbit exactly when

\[
2\epsilon\,\mathrm{onsite}(k,z_n) - 2g\,\mathrm{spread}(z_n)
 + I(\mathrm{pre}(z_n)-z_n) = 0
\]

at every step. This is the exact [native intensity budget](TriOctagon/Readouts.lean). `incompatible` excludes one orbit for the example starting with three ones and the specified unequal wells. The dictionary permits independent products when the intensity changes. It supplies no dynamics for choosing those products, no momentum history, and no physical mass or clock calibration.
