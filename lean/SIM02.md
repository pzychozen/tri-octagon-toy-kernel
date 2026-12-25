# Repeated drive and retained state

[The individual pulse checks](PULSES.md) now prove strict speed comparisons and bit differences on the extracted data. This page describes the earlier aggregate checks.

[RepeatedDrive.lean](TriOctagon/RepeatedDrive.lean) covers part of EARLY-02-01. It uses the [SIM02 v0.1 paper and records](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/SIM02_REPEATED_DRIVE_AND_RETAINED_STATE/publication/v0.1) as finite input. The namespace is `TriOctagon.RepeatedDrive`.

The inherited block is cycle 0. Update `200c+j` uses the incoming gate at that index and produces the speed at state `200c+j+1`. The new blocks are cycles 1 through 4. All transcribed decimals denote exact rationals.

| Theorems | Saved inputs | Result |
| --- | --- | --- |
| `mean_table`, `trends` | `review/INDEPENDENT_REVIEW_RESULTS.json` and `analysis/repeated_cycle_summary.csv` | Both four-row mean columns round as printed. The continuous means decrease. Repeated means fall, rise and fall, each exceeding eleven times its matched continuous mean. The repeated minimum 0.09857875041156328 rounds to 0.09858. |
| `renewed` | Repeated summary and peak phases from `analysis/repeated_phase_curves.csv` | Each restart exceeds twenty times the preceding final speed. Each new peak exceeds the first speed and thirty times its own block's last speed. The saved peak phases lie in {3, 4, 6}. |
| `tested`, `separated`, `no_tested_repeat` | `analysis/same_phase_summary.csv` | The two lists share (1,0), leaving 1,400 distinct comparisons. Given those column minima as lower bounds, both labeled mean residuals independently exceed 10⁻¹² and every bit Hamming distance is positive. Each failure alone excludes the paper's near-repeat criterion regardless of the two maximum residuals. |
| `restart_control`, `matched_boundaries` | `analysis/scalar_readouts.csv`, `cross_arm_all_states.csv` and `cross_arm_boundaries.csv` in the same directory, with the paper's first new switch index | At the common incoming gate the first new drive values differ. Positive residuals at state 201 precede the reported switch response at 203. Across the four new matched boundaries mean position residual grows and bit Hamming distance remains zero. |

The minima are bounds for separate columns and can occur at different phases. Cross-arm comparisons use equal update counts. Same-phase comparisons use different cycles within REPEATED. These observations concern the recorded labeled states only. Lean checks arithmetic on the stated inputs. Raw-array reduction, peak selection, random streams and native execution remain outside this proof. No conclusion about eventual recurrence follows.
