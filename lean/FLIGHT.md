# The full Fourier entrance

Build `lake build TriOctagon.FlightTheorem`. The result is `TriOctagon.Flight.entrance` in [FlightTheorem](TriOctagon/FlightTheorem.lean). Its conclusion expands in [CriticalCapture](TriOctagon/CriticalCapture.lean). It discharges the trajectory and parameter premises in [the last-step proof](ENTRANCE.md) for [Paper G, M3](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex#L286).

With the exact terminating-decimal coefficients, there is a unique host in the specified box satisfying the aligned equation. At the derived critical phase strength plus 1/200, the source Fourier input reaches the archived five-coordinate box at index 300 and the trapping region at 301. The subsequences at 301 + 2n and 302 + 2n converge to the exchanged native states with **one common rotation**. The limiting signs of Wₓ, Wᵧ and Γ are (+,+,−) on the first state and (−,−,+) on its partner.

## How to check the computation

1. [The critical parameter proof](CRITICAL.md) derives the host and eigenvalue bounds. At scale S = 2¹⁴⁰⁸ the exact phase strength lies between two consecutive integer multiples of 1/S.
2. [FlightBox](TriOctagon/FlightBox.lean) rounds interval arithmetic outwards. A Newton candidate is accepted as an integer square root only if both bounding inequalities hold. Otherwise the definition falls back to the exact natural square root.
3. [FlightMap](TriOctagon/FlightMap.lean) begins with the three complex numbers 1, (−1−i√3)/2 and (−1+i√3)/2. All three increments use the same simultaneous prestage. The checks require positive squared radii and denominators, and kicks inside [−1,1]. The sine of the relative phase is a normalized determinant. Its triple-angle polynomial avoids branch cuts.
4. [FlightHorner](TriOctagon/FlightHorner.lean) and [FlightTurn](TriOctagon/FlightTurn.lean) evaluate sine at the integer midpoint. In units of 1/S, the 113-term series costs at most 112 units for rounding, one for its tail and one for final division. The bound adds the larger distance to an input endpoint by the Lipschitz inequality for sine. Cosine uses the positive square root on this interval.
5. [FlightRun](TriOctagon/FlightRun.lean) reduces all 300 guards and the final inclusions using `decide +kernel`. [The six intervals](TriOctagon/FlightEndData.lean) have width 2⁻²⁵⁶ each. They are checked output bounds. No intermediate orbit or floating-point samples are inputs.
6. [FlightStep](TriOctagon/FlightStep.lean) proves the complex update enclosure. Induction in `propagation` transports it to the final state. The projection proof checks the nonzero anchor and each saved coordinate before applying contraction and convergence.

This proves sufficient entry at 301. It gives no minimum entry time, universal basin or binary64 equivalence. The native update remains unchanged.
