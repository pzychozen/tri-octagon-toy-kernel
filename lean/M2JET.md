# Paper G at the M2 host

[Paper G, local flip](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex#L191) · [Accepted data](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/evidence/branch/submitted/sources/m2_accepted_certificate.json) · [Formal jet algorithm](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/evidence/branch/submitted/sources/reference_implementations/gpt_m2_analytic_interval_review.py#L110)

Run `lake build TriOctagon.FlipTerminal`. The main results are in `TriOctagon.FlipJet`. [Full native attraction](ATTRACTION.md) now completes G-02.

## What the proof computes

[FlipHost](TriOctagon/FlipHost.lean) proves `unique_host` on the exact dyadic M2 box at the paper's rational wells, \(\epsilon=1/20\) and \(g=1/5\). It checks order and inward motion at the endpoints, takes a lattice fixed point and excludes a positive maximal difference between two solutions. `host_model` identifies the fixed point with \(M_u u=u\). This is an independent proof of the boxed root.

[FlipArithmetic](TriOctagon/FlipArithmetic.lean) encloses real expressions on the entire box using outward rounding at scale \(10^{30}\). [FlipBlock](TriOctagon/FlipBlock.lean) gives the slice basis, compression of the displayed imaginary block, and the orthonormal eigensystem of the symmetric two-dimensional matrix. [FlipResult](TriOctagon/FlipResult.lean) derives the simple crossing and the strict form inequalities \(0<y^TJ_Ry<0.7\|y\|^2\) for nonzero \(y\).

[FlipJet](TriOctagon/FlipJet.lean) works modulo \(t^4\) on \(u+t^2w/2+i t\eta\), using the host equation in the constant term. It keeps even real terms and odd imaginary terms through the phase kick and gauge. `slaving` checks \((I-J_R)w=B(q,q)\) via a diagonal solve and a scalar sum. `coefficient_real` encloses the direct cubic in \((0.2353870304413,0.2353870304414)\) and the slaved contribution in \((-0.1488621807197,-0.1488621807196)\). `pinned` yields

\[
0.0865248497217<c<0.0865248497219,\quad W_{q,x}>0,\quad W_{q,y}>0,\quad \Gamma_q<0
\]

for the formal coefficient and leading signals at the unique host. No precomputed sign or cubic value enters the proof.

## Scope

`reduced` derives the scalar local cycle and multiplier estimate under the explicit oddness, regularity and remainder hypotheses of `Flip.Normal`. The [native Taylor calculation](M2SERIES.md) now identifies the projected coefficient and controls its remainder along the specified input curves. The [native proof](ATTRACTION.md) uses the tangent to the actual exchanged branch and a transverse contraction estimate. It avoids a center manifold construction.

[FlipTerminal](TriOctagon/FlipTerminal.lean) uses the computed critical parameter directly. `terminal` proves a unique exchanged root in the [terminal domain](STRIP.md) for every \(\mu\in[0.004999,0.005]\), with local quotient attraction and a native lift. [The nonlinear continuation](ABCGRAPH.md) connects this endpoint to the normalized germ under three local enclosure hypotheses. [The critical bounds](CRITICAL.md) and [Fourier trajectory](FLIGHT.md) supply the tighter M2 data and the earlier updates separately.
