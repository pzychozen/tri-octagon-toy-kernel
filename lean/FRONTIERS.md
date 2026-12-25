# What Lean has checked and what remains

This pass started with [25 partial and seven pending claims](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/1fd95b914f76543a067d9ef117362eb43b90e808/lean/COVERAGE.md). Eight partial claims now have exact coverage, 17 remain partial and two previously pending claims gained narrower mathematical proofs. Across all 236 claims the totals are **212 Exact, 19 Part and 5 Pending**.

The [claim register](COVERAGE.md) gives the primary sources and the scope of each result. The [theorem index](THEOREMS.md) counts supporting lemmas as well as main theorems. Every ID from the starting set appears once below. Exact coverage applies to the stated result under its recorded premises. It does not certify an entire paper, a simulation runtime or an empirical interpretation.

## Exact coverage added

| Claim IDs | Result |
|---|---|
| EARLY-01-01 | [SIM01](SWITCHES.md) reproduces the eight-label switch decisions at all 201 states and all 14 toggles from the recorded gains and draws. The random stream and floating-point motion are external inputs. |
| EARLY-02-01 | [SIM02](PULSES.md) checks the individual speed inequalities at all 32 center/restart pairs and shows that all 1,400 corresponding bit-word comparisons differ. The result is finite and uses the recorded preparation. |
| ABC-03 | [Terminal attraction](STRIP.md) establishes a unique exchanged root in the stated domain, a local derivative bound and native lifting on 0.004999 ≤ μ ≤ 0.005. [The host calculation](M2JET.md) supplies a second direct construction of the terminal segment. The connection back to onset belongs to ABC-01. |
| RD-01 | [The two branches](TWISTED.md) exist analytically on one local neighborhood for the full step interval, including the normalized generator endpoint. |
| RD-02, DRIFT-01 | [The native expansion](TWISTED.md) derives the cubic coefficient with a uniform fifth-order remainder, conjugate reversal and coincidence of the selected rate and normalized response signs and zeros. The neighborhood is qualitative. |
| RX-01 | [Periodic exchange](CIRCLE_EXCHANGE.md) gives global two-sided mild evolution on the energy space with the actual profiles and work balances. Stronger spatial regularity is separate. |
| WT-03 | [Transport](TIME_CHART.md) constructs the time and spatial maps and a unique continuous forward mild path with total storage constant at every nonnegative time. It assumes prepared data and the stated measured geometry and clearance. |

## Partially covered

| Claim IDs | What is proved and what is missing |
|---|---|
| F-02, ATLAS-F-01 | [Angle limits](ANGULAR.md), [resonances](RESONANCE.md) and [quotient estimates](ANGLE_RATIO.md) handle coefficient limits, denominators and derivatives under common analytic bounds. Construct the native charts, scaled remainder bounds and phase-increment link. |
| G-02 | [The M2 calculation](M2JET.md) proves the unique host and a strictly positive formal cubic coefficient. Identify that jet with the analytic native quotient and justify the center-manifold remainder bounds. |
| G-03 | [Entrance](ENTRANCE.md) proves the step from 300 to 301 and subsequent convergence from the saved box. Certify the preceding trajectory, its gauge and the tighter saved M2 inputs. |
| ABC-01 | [The terminal strip](STRIP.md) is continuous. The earlier 128 continuation certificates and their joins remain. |
| HISTORY-01, KERNEL-01 | [The observer protocol](PROTOCOL.md) proves exact-real comparisons and a counterexample to inferring parentage from a zero residual. A separate executable test suite does not prove general program or floating-point equivalence. |
| SRG-ATTR-03 | [The CA04 schedule](CA04.md) stays unclipped over every block. Carry the chart, residual and derivative bounds through the 800 updates and certify the five entries. |
| CREDIT-01, CAP-03, ACCESS-01, RECEIVE-01 | [Registered launch bounds](LAUNCH.md) control the drive and its derivative. Connect the strong trajectories, profile estimates and comparison paths to the concrete work measurements. |
| GM01:COND-01 | [Static fields](STATICFIELD.md) include uniqueness with decay. Construct the singular scalar potential and justify the interior equations without assuming the inverse. |
| GM01:INH-04, GM01:EXT-02 | [Mass calibration](MASSTEST.md) proves a fixed-product obstruction on a native step and a test-body equivalence. Route selection, physical field laws and the identification of the three masses remain model choices. |
| GM03:GM03-09, GM05:C21 | [Storage and donor tests](BINDINGS.md) rule out specific identifications and show nonuniqueness. They cannot exclude every possible carrier or interface. |
| SRG-ORIG-01 | [Operator comparisons](EVIDENCE.md) separate the sampled circle, neighbor update, two grid compressors and sector symmetry. Historical lineage remains documentary. |
| ATLAS-01 | [The census](EVIDENCE.md) accounts for every frozen ID, class and disposition. The review judgments and runtime qualifications remain documentary. |

## Pending evidence and open physical questions

| Claim IDs | Limits |
|---|---|
| ORIG-01 | [The retrospective](EVIDENCE.md) records the author's motivation. Subsequent geometry cannot prove that history. |
| VOL-III-03 | [The archived evidence](EVIDENCE.md) passes file checks. The accepted finite scopes, missing original trajectories and runtime environments, R3 status and deferred study remain historical qualifications. |
| GM06:C24 | [The provenance audit](GM06_RECORDS.md) checks files, source references and navigation. These checks are separate from scientific proof. |
| GM01:OPEN-01, GM02:GM02-O1 | [The calibration inverse problem](CALIBRATION.md) shows when one extra work measurement would resolve the common scale. It supplies no independent measurements, physical carrier, clock, causal field dynamics or adoption of a backreaction law. |
