# What Lean has checked and what remains

The [earlier register](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/22c7a8fe45223312619fb469ebd81465ca90629e/lean/COVERAGE.md) lists 10 partial claims. The [next edition](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/fe00eb9935ff9995c86b73e4d09910d87ce40cc9/lean/FRONTIERS.md) reduced those ten to three. This page tracks their further mathematical extensions. The [current register](COVERAGE.md) covers **228 Exact, 3 Part and 5 Pending** across 94 papers. Five pending claims remain outside this pass. The [theorem index](THEOREMS.md) counts supporting lemmas as well as the main results. [Earlier work](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/22c7a8fe45223312619fb469ebd81465ca90629e/lean/FRONTIERS.md) documents the initial Fourier trajectory and local flip.

## Where the Fourier launch ends

[The continuation theorem](ABCGRAPH.md) shows that the pair approached by the Fourier launch at μ = 0.005 belongs to the same continuous family as the pair born at μ = 0. Every positive parameter through the endpoint has a nontrivial period-two orbit on that branch. Lean checked 4,480 scalar enclosures and all 127 joins. A [subsequent proof of attraction](CORRIDOR.md) covers both members of the pair throughout 0 < μ ≤ 0.005, including the previously open middle. It gives a local result modulo common rotation. The derivative estimate weakens toward the flip.

## Exact coverage and extensions

| Claim IDs | Result and scope |
|---|---|
| ABC-01 | [ABCCompleted](TriOctagon/ABCCompleted.lean) supplies all midpoint, parameter derivative and state derivative bounds to [the graph argument](TriOctagon/ABCSelection.lean). Uniqueness is restricted to the checked boxes and the prescribed onset limit. [ABCBridge](TriOctagon/ABCBridge.lean) identifies the two native limits with a single common rotation of the terminal pair. |
| GM01:EXT-02 | [Frozen mechanical response](SOURCE_TESTS.md) is unique at positive test mass given the static field laws and mass identifications. At zero inertia the acceleration is undetermined. The laws are premises of the extension. |
| GM03:GM03-09 | [The registered experiment](TriOctagon/CarrierExperiment.lean) tests the stated PHASE, EMA, RX and WT correspondences at all four controls. A matching energy account alone cannot supply the registered successor. Other carrier designs remain possible. |
| GM05:C21 | [The finite disk and the passive receiver](SOURCE_TESTS.md) show that identical costs permit opposite signs. A passive trajectory cannot recover the sign. Even the same accounts and silence tests permit distinct funded splits and receiver rules. The proof establishes this ambiguity without choosing a physical donor or changing a state update. |
| ATLAS-01 | [The v0.2 census](TriOctagon/AtlasWitness.lean) verifies one paired revision and one recorded pass per declared key, dispositions and references for 75 rows, three open interfaces and both runtime caveats. The result concerns frozen records. [The source audit](EVIDENCE.md) checks their transcription separately. |
| F-02, ATLAS-F-01 | [The native phase limit](PHASEUNIFORM.md) gives one small radius on compact strength bands, nonzero chirality, convergence of the normalized direction and the joint angle expansion. The fourth coefficient factors exactly as K(λ) sin(6φ). Direct scaling avoids a full linearizing change of variables. |

## Partial coverage extended

| Claim IDs | Result and remaining obligation |
|---|---|
| HISTORY-01 | [The observer clock](HISTORY_TESTS.md) reproduces the stated nearest-even clock operations across 1,024 updates. It first separates repeated addition from multiplication at update six. [An all-time comparison](TriOctagon/HistoryContrast.lean) shows that the complete channel correlation history can leave the sign of the EMA undetermined. [The comparison study](COMPARISON.md) proves optimal common-phase registration, delayed well divergence, bounds from printed magnitudes and a refusal census. Other floating-point operations and production provenance remain outside this proof. |
| KERNEL-01 | [The area comparison](HISTORY_TESTS.md) classifies all states that have the same area matrix. [AreaForecast](TriOctagon/AreaForecast.lean) proves a recovery criterion and exhibits equal powers and areas followed by unequal next powers. [A binary64 family](TriOctagon/AreaRounding.lean) loses all three exact nonzero areas at once. [The bilinear residual](TriOctagon/AreaResidual.lean) survives on the checked subrange. Full runtime correspondence remains open. |
| SRG-ORIG-01 | [January compression](HISTORY_TESTS.md) distinguishes sign, continuity and one-sided derivatives. [Tower II](TriOctagon/TowerZeta.lean) separates the zeta pole and static band limit from the stricter diagnostic cutoff. [Geometry and finite parts](ORIGINS_NEXT.md) separates the inradius ratio from the subtracted limits and proves an obstruction to extending a half-turn relation across zero on a fixed ring torus. Historical lineage and the original reasons for choosing constants still rest on documentary evidence. |
