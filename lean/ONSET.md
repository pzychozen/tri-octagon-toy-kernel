# The local M2 exchange branch

[Native attraction and multiplier](ATTRACTION.md) • [Paper G](M2SERIES.md) • [Continuation problem](ABCGRAPH.md) • [Native branch theorem](TriOctagon/ABCCycle.lean)

Run `lake build TriOctagon.ABCCycle TriOctagon.M2Projected`. The local arguments below assume the specified host box and fixed-point equation. [FlipHost](TriOctagon/FlipHost.lean) constructs the host. They require no numerical patch enclosures.

## An actual alternating pair

`TriOctagon.ABC.local_exchange` constructs a positive branch for every sufficiently small \(\mu>0\) at the paper's \(\lambda_c+\mu\). Its five coordinates solve \(Q_\mu(z)=Jz\) with \(J\) the conjugation reflection in the slice. The proof verifies nonvanishing channels and gauge and lifts this equality to the original triad. The exchange is nontrivial. Its amplitude satisfies

\[
a=\operatorname{projection}(z)>0,\qquad
\lim_{\mu\downarrow0} a^2/\mu = 9m_1/c .
\]

The normalized coordinates converge to the M2 jet. Given the three groups of bounds in [ABCGRAPH](ABCGRAPH.md), the continuing graph must coincide with this solution near zero. Existence here is local. It supplies no explicit interval reaching \(\mu=1/200\).

## How the division works

Use the signed amplitude \(a\) as independent variable. The real displacement is \(a^2 X\), the imaginary coordinates are \(a(q_1,q_2)+a^3Y(-q_2,q_1)\), and \(\mu=a^2\nu\). No square root occurs at this stage.

1. [ABCParam](TriOctagon/ABCParam.lean) and [ABCFull](TriOctagon/ABCFull.lean) compute the pointwise equation at zero after dividing the first three rows by \(a^2\) and the last two by \(a^3\). This uses all mixed terms in \(X\). The exact arithmetic expression language represents rational corrections, which [ABCRegular](TriOctagon/ABCRegular.lean) proves dense.
2. [ABCDivide](TriOctagon/ABCDivide.lean) uses the fundamental theorem of calculus along one coordinate. Each division integrates the partial derivative over a fixed unit interval. The one-sided trace limits on the dense set determine every required boundary value by continuity. [ABCStart](TriOctagon/ABCStart.lean) obtains **joint smoothness** across the entire zero-amplitude face locally at every normalized point.
3. [ABCInvert](TriOctagon/ABCInvert.lean) proves injectivity and the affine identity for the limiting system. [ABCImplicitLocal](TriOctagon/ABCImplicitLocal.lean) applies the implicit function theorem. The solution \(s(a)\) is smooth at the origin and locally unique there in signed amplitude and normalized coordinates.
4. [ABCPositive](TriOctagon/ABCPositive.lean) locally inverts \(a\sqrt{\nu(s(a))}\). Its derivative at zero is \(\sqrt{c/(9m_1)}>0\). Evaluating the inverse at \(\sqrt\mu\) produces the positive orientation in the paper's parameter.

## A separate scalar stability calculation

[M2Projected](TriOctagon/M2Projected.lean) studies a scalar map made by placing the amplitude on the quadratic embedding before each step of the native quotient and reading the critical projection afterward. [M2Slide](TriOctagon/M2Slide.lean) identifies the mixed derivative at zero. [M2Parity](TriOctagon/M2Parity.lean) and [M2Partials](TriOctagon/M2Partials.lean) use evenness of that mixed derivative to obtain a uniform bound at fixed parameter

\[
|f'_\mu(a)-(-1-9m_1\mu+3ca^2)|\le K(\mu^2+a^4).
\]

[M2Window](TriOctagon/M2Window.lean) derives the size and slope bounds on the shrinking amplitude interval. `projected_cycle` proves local attraction and the two-step multiplier \(1-36m_1\mu+O(\mu^2)\) for this scalar iteration. The proof makes no assumption that the quadratic embedding is invariant. The scalar multiplier estimate applies only to this projected map.
