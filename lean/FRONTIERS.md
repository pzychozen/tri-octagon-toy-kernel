# What Lean has checked and what remains

Of the 45 claims in this pass, 13 now have exact coverage, 25 have partial proofs and 7 remain pending. Across all 236 claims the totals are **204 Exact, 25 Part and 7 Pending**. The [claim register](COVERAGE.md) links each ID to its source, proof declarations and scope. The [theorem index](THEOREMS.md) counts individual results, including supporting lemmas.

## Exact coverage in this pass

| Claim IDs | Result under the source premises |
|---|---|
| OUTER-02 | [Ridge closure](RIDGE.md) proves completeness when every true supporting side has its adjacent maximal facet in the list. |
| OUTER-01, OUTER-03, OUTER-04 | [The closed A–B family](OUTER.md) has one interior transition. The facet counts are 56, 50 and 44. Six patches regroup, 38 label sets persist and no maximal facet has ten distinct vertices. |
| CZ-03 | [Five observations](ZCONTACT.md) enclose the initial state and four native updates on the whole specified input box. Only the first update places the observation inside the band. |
| NPC-01 | [Native potential](LOCALDESCENT.md) decreases locally off the admitted fixed circle under both strict normal stability tests. |
| A-03 | [Transverse dynamics](FLOQUET.md) separates derivative tests from attraction, including a neutral counterexample. The sampled parameter region remains numerical evidence. |
| F-01 | [Finite signed angle](ANGULAR.md) has the fourth-order sine coefficient on the specified phase-off branch. |
| RD-03, RD-04 | [Drift](DRIFTCHECKS.md) has the stated small-step orders on the supplied branches. Aligned and conjugate chiral states can give different signed advances at the same parameters. |
| ABC-02 | [Cycle lifting](ALTERNATING.md) gives a primitive two-cycle and its neutral common-phase family from a regular exchanged quotient pair. |
| GM02:GM02-02 | [Finite radial profiles](RADIALPROFILE.md) give exact mutual energies and their time derivative for separated supports. |
| GM06:C23 | [Saved control values](LOOPTABLES.md) give 15 checked roundings and 12 secondary comparisons. This verifies the table arithmetic at the recorded resolutions. The numerical integration was not rerun. |

## Partial proofs and remaining premises

| Claim IDs | What would complete the link to the source |
|---|---|
| F-02, ATLAS-F-01 | [Angle limits](ANGULAR.md) and [all-degree resonances](RESONANCE.md) cover coefficient limits and the resonance interval. Derive the phase variation, uniform analytic charts and limiting denominator for the native map. |
| G-02 | [Scalar onset](ALTERNATING.md) needs the native reduction and transverse estimates at the critical point. |
| G-03 | [Capture](ALTERNATING.md) gives a limiting rotation once the quotient is trapped. Verify the 301-step entrance, trapping and contraction estimates. |
| ABC-01, ABC-03 | [Continuation and attraction](ALTERNATING.md) require certificates for 128 intervals, their endpoint identifications and the native derivative enclosures across the final interval. |
| RD-01, RD-02, DRIFT-01 | [The aligned branch](DRIFTCHECKS.md) is controlled. Establish the chiral inverse and regularity estimates, derive the analytic quotient and identify the source Taylor coefficients. |
| SRG-ATTR-03 | [The CA04 return map](CA04.md) has a conditional attraction proof and five entry enclosures. Propagate the actual 800 updates to certify the map and those enclosures. |
| RX-01 | [Global mild evolution](MILD.md) assumes an isometric free group and bounded feedback. Construct the periodic translation and profile operators and verify their regularity. |
| WT-03 | [Forced intervals](SLABS.md) have existence, uniqueness and work identities for integrable inputs. Supply the actual histories, receiver evolution and matching of work across intervals. |
| CREDIT-01, CAP-03, ACCESS-01, RECEIVE-01 | [Exchange bounds](EPISODES.md) use the specified stock denominators. Verify the strong trajectories, launches, operator bounds and comparisons for the concrete preparations. |
| GM01:COND-01 | [Static fields](STATICFIELD.md) use a scalar Newton inverse for the interior laws. Construct that singular integral and prove all-space uniqueness. |
| GM01:INH-04, GM01:EXT-02 | [Calibration and virtual work](ACCOUNTING.md) expose the extra choices in connecting native intensity, transport and physical source, passive and inertial masses. A physical assignment requires its own premises. |
| GM03:GM03-09, GM05:C21 | [Signed storage and launch](ACCOUNTING.md) show what energy and cost alone lose. Identifying an actual carrier, donor and autonomous receiving law remains open. |
| HISTORY-01, KERNEL-01 | [The matched polar law](HISTORICAL.md) and [seven-term identity](AXIAL_LEDGER.md) hold over ideal scalars. Documentary lineage, versioned binary64 behavior and the supplied-pair contract require separate checks. |
| EARLY-01-01, EARLY-02-01 | [Sequential motion](EARLY_MOTION.md) takes draws as inputs. [The repeated-drive check](SIM02.md) uses recorded minima for 1,400 comparisons. Reconstructing the random checkpoint, trajectories and reductions would require additional evidence. |

## Pending evidence and model choices

| Claim IDs | Why these stay open |
|---|---|
| ORIG-01, SRG-ORIG-01 | The author's motivation and the historical operator lineage are documentary questions. |
| VOL-III-03 | SIM06 and SIM07 have finite reconstruction scopes with missing trajectories or runtime details and explicitly deferred work. |
| ATLAS-01 | The frozen census of 75 rows records a particular documentary checkpoint, including open interfaces. |
| GM06:C24 | Provenance concerns the archive and how evidence is traced through it. |
| GM01:OPEN-01, GM02:GM02-O1 | Source selection, calibration, a physical carrier and clock, causal transport, backreaction and empirical tests require further model choices or evidence. |

The pending entries retain their original source links. A new definition alone would leave these questions unanswered.
