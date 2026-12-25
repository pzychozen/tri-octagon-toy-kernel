# Drive bounds from the registered six coordinates

[LaunchLaw](TriOctagon/LaunchLaw.lean) and [LaunchControl](TriOctagon/LaunchControl.lean) connect [the periodic exchange](CIRCLE_EXCHANGE.md) to the [finite-time proofs](EPISODES.md). The [registration and coherent preparation](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_FINITE_CAPACITY_ACCESS/publication/v0.1/manuscript/model.tex) are evaluated on the actual bilinear port.

Write \(G=\kappa_{\rm in}\lambda_g\) and \(k=|G|\sqrt{8/7}\). For a general yaw the output square norm is \(G^2[8(\sin\delta\,X+\cos\delta\,Y)^2+6Z^2]/7\), with \(X,Y,Z\) the cross product components. Lagrange's identity gives the bound for the two bilinear slots. Applying it to the derivative and to a midpoint gives

\[
 |f(x)|\le k|x|^2/2,\qquad \|J(x)\|\le k|x|,\qquad
 |f(x)-f(y)|\le k(|x|+|y|)|x-y|/2 .
\]

At yaw \(\pi/4\), the coherent preparation \((1,e^{i\phi},1)\) has squared length 3 and squared drive \(10G^2\sin^2\phi/7\). The same calculation supplies the exact forcing coefficient at any nonnegative profile weight. `LaunchControl.access` uses these two identities in the 1053/4096 access bound.

[The original feedback law](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_FINITE_CAPACITY_ACCESS/publication/v0.1/manuscript/proof.tex) gives the bound on \(J\,\dot x\) using the weighted adjoint. `rescaled` derives the normalized derivative estimate \(\|d'(s)\|\le\|U(s)\|\) by the chain rule with \(s=\nu t\). The bound includes both native coupling factors.

For the concrete continuous exchange, the subsequent [strong launch](STRONG_LAUNCH.md), [transfer and credit](TRANSFER.md) and [receiving](RECEIVING.md) proofs discharge the solution, propagation and measurement obligations under the specified rate, damping and preparation hypotheses.
