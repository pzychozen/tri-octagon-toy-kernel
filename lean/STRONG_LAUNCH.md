# From the periodic exchange to finite-time access

Run `lake build TriOctagon.AccessFlow`. This proof supplies the concrete trajectory and propagation estimates left open in [LAUNCH](LAUNCH.md) and [EPISODES](EPISODES.md) for [ACCESS-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_FINITE_CAPACITY_ACCESS/publication/v0.1/manuscript/theorem.tex#L8). It uses the two-sided [periodic exchange](CIRCLE_EXCHANGE.md).

## Parameters and theorem

`TriOctagon.EmptyLaunch.Setup.access` in [AccessFlow](TriOctagon/AccessFlow.lean) uses the [original energy coordinates](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_FINITE_CAPACITY_ACCESS/publication/v0.1/manuscript/model.tex). In `Setup`, x is the initial native vector multiplied by √α, n = η_N/α, k = κ/√β_R, and g,b are the two registration gains. The receiver coordinate is √β_R z. The speed c, n and k are positive. The preparation has an empty carrier and receiver. For a circle of period L > 0, the profile width ε and contact offset a obey 0 < ε < a and 2a ≤ L/2. Write r² = 2/(3ε) and d² = 2/ε³. Here d denotes the derivative norm, so its square is the paper's d.

The theorem takes α > 0, a phase φ in (0,π/12), x = √α times the registered coherent vector, and yaw π/4. It requires ν > 0 with

\[
ν^2=n^2 r^2\lVert K\rVert^2\lVert x\rVert^2/2,\qquad
c^2 d^2+k^2r^4\le ν^2 r^2/4.
\]

It proves that the sum of actual carrier and receiver stocks at 1/ν strictly exceeds 1053/4096 times α(1−cos φ), which strictly exceeds one quarter of that positive ceiling. The formula for the ceiling is the benchmark here. The theorem does not optimize it anew.

## How the input estimates are obtained

* [TentMetric](TriOctagon/TentMetric.lean) integrates the wrapped tents against circle arclength. `TentMetric.mass` proves the exact paired squared norm from disjoint support. [TentSlope](TriOctagon/TentSlope.lean) differentiates the translates away from the three corners of each tent and proves convergence in L² by dominated convergence. The bound uses the exact support measure. [TentPort](TriOctagon/TentPort.lean) assembles the two oppositely travelling fields. `ContactPort.generator` bounds the free derivative by cd times the input norm.
* [OrbitSlope](TriOctagon/OrbitSlope.lean) differentiates the group orbit of a Duhamel integral. Regular forcing and regular initial data suffice. Its `Jet.skew` follows from preservation of norm. [ExchangeSlope](TriOctagon/ExchangeSlope.lean) applies this to the actual forcing, proves the paired Gram identity `Setup.YI`, and upgrades the unique empty-launch solution to a strongly differentiable trajectory. No claim about arbitrary rough initial data is needed.
* [LaunchFlow](TriOctagon/LaunchFlow.lean) projects away the native coordinates. `Setup.actual` gives the evolution of that projection. `stock_out` identifies half its squared norm with the two external stocks. `Setup.native` and `Setup.drift` control the registered forcing on this same trajectory. [AccessFlow](TriOctagon/AccessFlow.lean) bounds the propagation and receiver contributions as orthogonal terms, constructs the rescaled comparison window, and evaluates the stock at its endpoint.

These results apply to the continuous exchange stage. The discrete native kernel and the separate added delay lines do not enter this proof.
