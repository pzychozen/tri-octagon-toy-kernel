# Continuous exchange certificates

These four proofs concern a continuous exchange model with weighted external storage. They start from strong paths and explicit estimates. The native discrete map alone does not supply such paths.

## One path for the credit and transfer estimates

[Same-trajectory credit](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SAME_TRAJECTORY_NATIVE_CREDIT/publication/v0.1/manuscript/theorem.tex) and [recoverable transfer](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECOVERABLE_TRANSFER_AND_PROJECTION_CAPACITY/publication/v0.1/manuscript/transfer.tex) use \(s=\omega\kappa t\). In `TransferWindow.Path` the velocity of the actual rescaled external state is the sum of its skew part and an injected drive. The comparison path uses the initial drive and excludes the propagation residual. Both start empty. The path supplies skew cancellation, port bounds, drive and Jacobian bounds, and the pointwise propagation estimate.

* `Episode.compare` regularizes the norm at zero and compares the resulting derivative with a primitive. `TransferWindow.external`, `measured` and `drift` obtain the finite-time estimates for the state, observed output and drive change.
* `AngularResidual.angle` splits the integral of the absolute sine at \(\pi\). It contributes 3 at \(3\pi/2\) and 4 at \(2\pi\). `TransferWindow.coefficients` checks the conversion of the angular error budget and both credit constants to the published scales. In that theorem \(r,d\) denote the two profile norms \(\sqrt m,\sqrt{d_{\rm paper}}\).
* `NativeCredit.witness` bounds both terms of the signed two-port product error. `TransferWindow.same_path` combines the finite threshold with the supplied launch expansions, power conversion at \(T/\kappa\), continuity and native balance. It gives early positive powers and receiver stock, the negative later power witness, an interval of strict credit and a lower bound on the native gain.
* `TransferWindow.transfer` uses the projected sine and cosine amplitudes of the reference and the sufficient error threshold. `Concentration.Account` requires contractive slot norms, the squared norm split and one conserved account. With stock scale \(\eta_N^2/(2\kappa^2)\), the receiver share and net native recovery are each at least \(80/81\) of the external stock at \(\pi\). Final receiver stock is at most \(1/81\) of its own intermediate value. This ratio certificate only needs the error part of the published maximum threshold. The separate credit witness uses the other part.

## Access and receiving

[Finite-time access](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_FINITE_CAPACITY_ACCESS/publication/v0.1/manuscript/proof.tex) uses \(s=\nu t\). `Access.Window` represents the external state in units \(A_0/\nu\) and the injected drive change in units \(A_0\). The hypotheses include unit launch, the rate bound \(\|l\|\le1/2\), the pointwise drive derivative bound and skew cancellation along the state and the difference from its linear reference.

`Access.coarse` bounds the path by \(s+s^2\) on \([0,1]\). A finite sequence of polynomial comparisons in `Access.comparison` then gives a reference error at 1 of at most \(8/45+1/4\). This yields the required amplitude \(>9/16\) without an infinite series. `Access.factor` checks the launch coefficient and `Access.access` gives external storage \(>1053C/4096>C/4\) at \(1/\nu\).

[Receiving and recovery](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_CAPACITY_RECEIVING_RECOVERY/publication/v0.1/manuscript/theorem.tex) uses \(s=\varpi t\). `ReceivingEpisode.Model` uses \(\sqrt{2C}\) for the state and error unit, so the initial shifted state divided by \(\sqrt2\) has unit norm. The supplied work and residual inequalities are the differential inputs to `primitive_bound` and `uniform`. A reciprocal comparison and the two half-turn integrals give error \(<1/10\). `regime` checks the endpoint inequalities, `oscillator` verifies the three normalized comparison ODEs and `reference` checks the projected margin.

`ReceivingEpisode.recovery` links the access path to the same stock by the normalized launch factor. It proves receiver storage \(>C/4\), carrier and residual final stocks \(<C/100\) at their respective landmarks, and net recovery \(>24/25\) relative to each of the two earlier external stocks.

## Scope

The proofs do not construct the underlying periodic Sobolev solution, prove uniqueness, derive the pointwise operator bounds from the tent profiles, or derive the initial asymptotic expansions. In the receiving model the reduction of the full comparison to its projected oscillator and the work inequalities for the shifted state are explicit premises. No claim of monotonic recovery, exact nonlinear period or identity of the recovered stock follows.
