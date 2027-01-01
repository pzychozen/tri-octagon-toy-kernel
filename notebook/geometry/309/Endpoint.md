# What happens beyond 1/200?

The selected native two-cycle persists on both sides of 1/200. In particular its existence, sign reversal and local attraction cannot distinguish that value from its neighbors. Even capture from the prescribed Fourier input persists in a smaller two-sided neighborhood.

## The spare interval

For the unique certified host let $m$ be the selected multiplier. The native phase strength is $\lambda=(1+1/m)/9+\mu$. The strip proof already tests the closed rectangle with strength between 0.372475394 and 0.372476395. At the same host the checked 1,408-bit bounds imply

$$
  0.367476394604213536 < (1+1/m)/9 < 0.367476394604213537 .
$$

Thus the available upper parameter $e=0.372476395-(1+1/m)/9$ satisfies

$$
  0.005000000395786463 < e < 0.005000000395786464 .
$$

This upper bound describes the box used in an existing proof. It supplies no evidence of a physical transition at $e$.

## Connecting the graph

[Endpoint.lean](../lean/modules/Endpoint.lean) imports the public ABC corridor result. On $[0.004999,e]$ the preconditioned update is a contraction on the same closed ball. The center estimate and contraction bound put each unique root strictly inside the ball. The derivative of the update has norm at most $1/4$, so the derivative of the fixed-point residual has trivial kernel. The local analytic implicit theorem then gives analytic continuations, which agree with the selected roots by uniqueness. On the old terminal strip the connectedness theorem identifies these roots with the original graph. This produces one analytic quotient branch throughout $0<\mu<e$.

Local attraction uses the independent native two-step derivative test in the strip coordinates, with norm strictly below 0.9601. The bound $1/4$ concerns only the solver. The native result includes attraction of both parities modulo a common rotation, primitive period two, and the signs $(+,+,-)$ for $w_x,w_y,\gamma$ with exact reversal on the second member. In particular these properties and real analyticity of both native states hold on $|\mu-1/200|\le395786463/10^{18}$. This does not give a uniform basin or global attraction.

## Fourier capture persists as well

[Arrival.lean](../lean/modules/Arrival.lean) keeps the original Fourier launch and verifies capture for every real parameter in

$$
  |\mu-1/200| \le 2^{-1424}.
$$

The radius is about $2.1542\times 10^{-429}$. This is a rigorous neighborhood in real arithmetic. It would be invisible in an ordinary floating-point scan. No estimate of the true maximal range of capture follows.

The retained flight certificate covers a whole dyadic cell in the phase strength with width $2^{-1408}$. The new check uses the same high-precision host enclosure and evaluates the nominal phase strength with sixteen more bits. It is at least $2^{-1424}$ inside both cell boundaries. Changes in $\mu$ shift the phase strength by exactly the same amount. The certified 300-step propagation therefore works throughout the smaller interval.

The flight cell lies inside the narrow target enclosure. Reapplying the preconditioned error estimate keeps the root in the required trap. At update 301 the gauge-projected Fourier trajectory lies in the same Up box. The two subsequences starting at 301 and 302 converge to the two corresponding native states with one common limiting rotation for each parameter. The rotation may depend on the parameter.

This rules out exact selection of $1/200$ by the conjunction of these qualitative properties. A different quantitative selection principle remains possible.

## Verification

[Endpoint.lean](../lean/modules/Endpoint.lean) contains `TriOctagon.Endpoint.continuation` and `TriOctagon.Endpoint.not_a_boundary`. [Arrival.lean](../lean/modules/Arrival.lean) proves `TriOctagon.Arrival.fourier_neighborhood` and `TriOctagon.Arrival.interior_capture`. See [the first-entry result](../vesica-g/First.md) for the stronger timing statement.
