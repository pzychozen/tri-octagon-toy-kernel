# Analytic remainders at M2

[Paper G, local flip](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex#L191) · [ABC, removable equation](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/main.tex#L265) · [Native Taylor expansion](M2SERIES.md)

Run `lake build TriOctagon.M2ArcGerm`. The premises are the M2 host box and its fixed-point equation. The proofs use no patch enclosures.

## Projected response and slope

[M2Germ](TriOctagon/M2Germ.lean) proves `TriOctagon.M2Series.joint_analytic` for the native five-coordinate quotient near \((\mu,z)=(0,0)\). [M2Factor](TriOctagon/M2Factor.lean) applies iterated divided slopes to a bounded remainder to recover an analytic factor. With \(p,Z_w\) as in [M2SERIES](M2SERIES.md), `analytic_germ` gives, for each fixed \(\nu\),

\[
S_\nu(a)=p^\top Q_{\nu a^2}(Z_w(a))
=-a+(c-9m_1\nu)a^3+a^5 G_\nu(a)
\]

where \(G_\nu\) is analytic at zero. `slope_remainder` bounds the error in \(S_\nu'(a)\) after the quadratic term by \(K_\nu |a|^4\). This derivative follows the parabola \(\mu=\nu a^2\). Holding \(\mu\) fixed gives a different derivative when \(\nu\ne0\). The result concerns the projected quadratic embedding. The [fixed-parameter estimates](ONSET.md) establish the projected cycle. A [separate argument](ATTRACTION.md) proves the full attraction result directly.

## Divided residual at the normalized centre

[M2ArcGerm](TriOctagon/M2ArcGerm.lean) addresses the full five-coordinate residual at the computed point `ABC.m2 u`, including its correction along the second imaginary mode. `TriOctagon.ABC.numerator_order` proves bounds of order four in the real coordinates and five in the imaginary coordinates. `divided_germ` and `divided_analytic` give

\[
R_{\mathrm{signed}}(a)=a^2 G(a)
\]

with \(G\) analytic at zero. On the positive chart, \(a^2=\mu/\nu_0\) with \(\nu_0=c/(9m_1)>0\). `centre_right_derivative` establishes the right derivative in the original parameter at zero, with witness \(G(0)/\nu_0\). This proof gives existence at a single normalized point. [ABCParameterSweep](TriOctagon/ABCParameterSweep.lean) verifies the derivative enclosure over the first patch, including the one-sided derivative at zero.
