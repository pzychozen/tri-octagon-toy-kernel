# Native Taylor expansion and the M2 onset limit

[Paper G, local flip](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex#L191) · [ABC, divided equation and M2 germ](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/main.tex#L236) · [Formal coefficients and host box](M2JET.md)

Run `lake build TriOctagon.M2Centre`. The expansion uses the signed amplitude \(a\). The ABC chart uses \(t=a^2=\mu/\nu\).

## What the coefficient measures

Write \(Q_\mu\) for `BranchChart.q` at the exact M2 host, \(p=(0,0,0,q_1,q_2)\) and \(Z_v(a)=(a^2v/2,aq_1,aq_2)\). [M2Taylor](TriOctagon/M2Taylor.lean) proves `TriOctagon.M2Series.pinned_remainder` at the unique boxed host. For some finite constant \(C\) and all sufficiently small real \(a\),

\[
|p^\top Q_0(Z_w(a))-(-a+c\,a^3)|\le C|a|^5,\qquad
0.0865248497217<c<0.0865248497219.
\]

`trace_jet` permits any of the real displacement expressions \(v\), including the direct case \(v=0\). `real_residual` bounds the change of each slaved real coordinate by \(O(a^4)\). The coefficients follow from exact local identities on the native map.

- [M2Series](TriOctagon/M2Series.lean) and [M2Angles](TriOctagon/M2Angles.lean) track bounded remainders through products, reciprocals, roots, trigonometric functions and the positive real branch of the complex argument.
- [M2Pre](TriOctagon/M2Pre.lean), [M2Sync](TriOctagon/M2Sync.lean) and [M2Gauge](TriOctagon/M2Gauge.lean) apply that calculus to the prestage, both harmonic-3 neighbors and rotation by the conjugate anchor phase. `regular` checks the live prestage and positive anchor near zero.
- [M2Linear](TriOctagon/M2Linear.lean) verifies the critical multiplier and quadratic slaving. [M2Left](TriOctagon/M2Left.lean) extends the left eigenvector identity to arbitrary three-component inputs.

## Why the unknown cubic correction cancels

[M2Variation](TriOctagon/M2Variation.lean), [M2Feedback](TriOctagon/M2Feedback.lean), [M2Moving](TriOctagon/M2Moving.lean) and [M2Divided](TriOctagon/M2Divided.lean) allow

\[
\Re y=u+a^2w/2+O(a^4),\quad \Im y=a\eta+a^3z+O(a^5),
\quad \mu=\nu a^2+O(a^4).
\]

For every fixed \(z,\nu\), `Input.exchange_jet` and `Input.exchange_limit` give the projected sum of the current input and its gauged output as \((c-9m_1\nu)a^3+O(a^5)\). The term \(\eta^\top z\) in the input cancels its negative in the output. The proof keeps the angular and gauge corrections through this cancellation.

## Removing the zero-amplitude division

[M2Modes](TriOctagon/M2Modes.lean) resolves both imaginary coordinates. [M2Arc](TriOctagon/M2Arc.lean) inserts the exact normalized M2 point, including its noncritical correction along \((-q_2,q_1)\). [M2Centre](TriOctagon/M2Centre.lean) proves `TriOctagon.ABC.centre_limit`. At this point all five components of the actual divided residual converge to zero as \(\mu\downarrow0\). The only premises are the host box and fixed-point equation. The argument needs no patch derivative enclosures.

The bounds are local and their constants are existential. This work leaves open the invariant center manifold, uniform parameter-dependent slope estimates on it, and the local attraction conclusion of G-02 without additional hypotheses. The centre limit concerns one normalized point. It does not certify the full patch boxes.
