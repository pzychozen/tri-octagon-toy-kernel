# Phase bridges on the selected planes

[Hamiltonian.lean](TriOctagon/Hamiltonian.lean) continues the [fixed-frame construction](GEOMETRY3.md). All rates here refer to the comparison clock.

## Orientation

[Phase Bridge II](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/phase_bridge_II/PHASE_BRIDGE_II_CODEX_REVIEW.md#L63) chooses $\omega=dq\wedge dp$ and $\iota_X\omega=dH$. For $H=\nu(q^2+p^2)/2$, `derivative` computes $dH$ in an arbitrary direction. `contraction` tests the two coordinate vectors and proves the converse for every vector. Hence $X=(\nu p,-\nu q)$. `complex_rate` gives $\dot\Omega=-i\nu\Omega$, and `solution` checks the initial value and derivative of $e^{-i\nu t}\Omega(0)$.

## When several clocks share a Hamiltonian

[Phase Bridge III](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/phase_bridge_III/PHASE_BRIDGE_III_ACCEPTED_RESULTS.md#L9) uses $\Omega=\sqrt{2I}e^{i\phi}$. For $I>0$, `chart_derivative` differentiates along an arbitrary line, and `area` evaluates the alternating form on two such derivatives. Their signed area is exactly the original $dI\wedge d\phi$. The angle at the origin is excluded.

For a law depending on actions alone, write the clock one-form as $A=-\sum_i\varpi_i\,dI_i$. The minus sign follows from the same contraction convention. `partial_rate` computes its coordinate derivatives. `symmetric` promotes equality on coordinate vectors to equality for all pairs by expanding two finite sums. `integrability` proves both directions on any open convex chart in finite dimension.

* A primitive implies symmetric second derivative, hence equal cross-partials of the rates.
* Equal cross-partials give a primitive by the convex Poincaré lemma.

Every interior point admits such a chart. A single global primitive on a domain with holes would require further justification. Neither the rate law nor the choice of harmonic follows from this coordinate change.
