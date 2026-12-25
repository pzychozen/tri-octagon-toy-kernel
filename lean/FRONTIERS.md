# What Lean has checked and what remains

This review follows the [19 partial claims](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/f1e69e23f4441f8ba25c322ce97e910461cf5f84/lean/COVERAGE.md) from the [previous review](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/f1e69e23f4441f8ba25c322ce97e910461cf5f84/lean/FRONTIERS.md). Nine gained exact coverage and ten gained additional proofs. Across 236 claims in 94 indexed papers, the [register](COVERAGE.md) now lists **221 Exact, 10 Part and 5 Pending**. The five pending rows were outside this pass. The [theorem index](THEOREMS.md) includes supporting lemmas. Exact coverage refers to the claim under its stated premises.

## The two ends of the alternating branch

Near onset, every sufficiently small positive μ admits a locally attracting alternating pair. At μ = 1/200 the exact Fourier start reaches the trapping region at update 301. Both statements stand independently of the 128-interval calculation. Neither result bounds the distance from onset over which the local argument works. The open question is whether one branch connects these endpoints throughout the interval.

## Exact coverage added

| Claim IDs | Result |
|---|---|
| G-03 | [From the Fourier start](FLIGHT.md), Lean encloses 300 native updates, proves [entry at 301](ENTRANCE.md) and convergence to one constant rotation of the full two-cycle. [The full trap](TRAP.md) has a weighted two-step contraction bound of 4789/5000. Entry at 301 suffices without a claim of earliest entry. |
| G-02 | [The local branch](ONSET.md) solves all five quotient equations. [Attraction](ATTRACTION.md) lifts to the native states with one limiting phase. The two-step multiplier is 1 − 4σμ + O(μ²). The signed readouts reverse and the limit of ∣W∣/√μ lies strictly between 25.000075367 and 25.000075368 in the stated normalization. |
| ACCESS-01, CREDIT-01 | Under the stated preparation, rate and damping hypotheses, [the launch](STRONG_LAUNCH.md) exceeds 1053/4096 of joint capacity outside the native system at time 1/ν. [The same solution](TRANSFER.md) shows early debit and later strict total native credit. |
| CAP-03, RECEIVE-01 | [Concentration and recovery](TRANSFER.md) reach at least 80/81 of the specified transferred stock. In [the receiving episode](RECEIVING.md), receiver storage exceeds one quarter of joint capacity and later net recovery exceeds 24/25 of each specified intermediate external stock. |
| SRG-ATTR-03 | [The full 800-update return](RETURN.md) at α = 1/32 contracts on the two original rectangles. Five specified starts enter after one block. Convergence holds at every fixed phase of the repeating schedule. Minimal period and global capture remain separate questions. |
| GM01:COND-01 | [The Newton inverse](NEWTON.md) for smooth compact sources and [the windowed Fourier formula](WINDOWMODE.md) at nonzero frequency complete the static field results. The expanding windows avoid assuming absolute integrability of the potential. |
| GM01:INH-04 | [Inherited mathematics](INHERITED.md) covers screened radii, the response metric, storage and travel in declared channels and the conditional collinear mass-shell criterion. The premises specify the channels and the scope of the triad model. |

## Partial coverage extended

| Claim IDs | Checked result and remaining obligation |
|---|---|
| ABC-01 | [Continuation](ABCGRAPH.md) verifies the 128 patch tests and 127 joins, derives continuity at roots and identifies the normalized onset and terminal root under three families of bounds. Still required on each patch are the midpoint residual, the parameter derivative at the center over the interval and the state derivative throughout the ball and interval, all derived directly from the nonlinear expressions. |
| F-02, ATLAS-F-01 | [Phase insertion](PHASERESPONSE.md) and [finite response](PHASEFINITE.md) treat every finite horizon and the limiting coefficient. Exchanging the parameter derivative with the infinite-time limit still requires common holomorphic charts and uniform scaled estimates for the native recurrence. |
| HISTORY-01, KERNEL-01 | [Observation histories](HISTORY_ROWS.md) include initialization, cache rules and all seven exact snapshot diagnostics. The proofs use model recurrences and supplied observations. Production version history, runtime behavior and floating-point equivalence require separate evidence. |
| ATLAS-01 | [The atlas checks](HISTORY_ROWS.md) reconcile 75 rows, 347 references and 138 recorded statuses. [Record comparison](EVIDENCE.md) checks the transcription against the pinned files. Historical execution and the two Windows runtime caveats remain qualifications. |
| SRG-ORIG-01 | [Operator history](EVIDENCE.md) separates chosen constants, static reindexing, state guards and update order. The historical lineage and the author's motivations remain documentary. |
| GM01:EXT-02 | [Mechanical response](RESPONSE.md) covers smooth force probes, virtual work and the ambiguity in calibration. Identifying physical masses and selecting a mechanical response law require independent input. |
| GM03:GM03-09 | [Carrier comparisons](CARRIERSWITCH.md) test PHASE, WT and RX and exhibit equal energy with different native successors. These tests cover the specified switches. They leave open the choice of a complete carrier and its physical interpretation. |
| GM05:C21 | [Source and receiver](RESPONSE.md) gives distinct allocations at fixed cost and accounts, and indistinguishable passive histories. The missing donor and autonomous receiving dynamics remain design questions. |
