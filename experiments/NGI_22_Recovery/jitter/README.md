# NGI 22 · What slips by one tick?

**The open end alternates every tick.** A lower launch on an even tick can reach the upper side 15 ticks later. With a travel time of 14 or 16 ticks, the upper side is closed at arrival. The reverse direction obeys the same constraint. A sensor that reports a real contact with an assumed even flight time contradicts this registration immediately.

[Replay](jitter.mjs) · [Combined counts](summary.csv) · [Per preparation](per-seed.csv)

These are simulations of 047 Exchange at origin 30°, scale 0.84, offset 30°, with the usual 82° reach and local flips. Both cohorts use the pilot’s 25% whole-contact erasure stream. The 31-step observer starts without either pole sign. A source answer specifies the launch tick, its scheduled end and its letter. It never uses the hidden ledger to infer a source.

## Wrong delay in the observer

Keep the flights unchanged. In each preparation with a surviving contact from tick 16 through 4984, select one such contact by index (seed × 32833 modulo count). Link it to the wrong tick while leaving every other link at 15. This is a deliberately faulty timing hypothesis. Its selected link can wrongly reuse a launch. Compare the bare constraint solver with a check that a contact must have an odd delay.

| Delay at selected contact | Contradictions | Mistaken singletons | Withdrawn, all | Withdrawn, mistaken | Released | Wrong after release |
|---|---:|---:|---:|---:|---:|---:|
| 15 throughout | 0 | 0 | 0 | 0 | 115,782 | 0 |
| 14 | 92 | 34 | 592 | 14 | 74,317 | 20 |
| 16 | 139 | 71 | 541 | 4 | 75,792 | 67 |
| 14 or 16, check parity first, each | 252 | 0 | 746 | 0 | 54,846 | 0 |

Each arm starts with 165,335 observed contacts across 256 preparations, 252 eligible for injection. Contradictions count halted preparations. All other columns count answers, including effects on neighboring inferences. The 14 and 16 arms released 18 and 60 wrong **letters** respectively. The remaining two and seven mistakes gave a matching letter on the wrong end and tick. The parity check protects the reader at a high cost because this experiment deliberately stops on the first contradiction.

## Actual delay variation

Select each launch for a one-tick shift with probability 1/8 from a second deterministic stream. Advance all selected flights in one arm, delay the same flights in the other. Recompute contacts, reversals, departures and destinations after each change. The Z sequence and launch opportunities stay fixed. Deliveries sharing a tick are tested individually with no added queue. Only the nominal flight can reach its scheduled opposite end. This variable-duration replay is an isolated extension of the 047 observer. The test verifies its unperturbed routing and pole updates against the original simulator at every tick.

The two shifts of 41,328 launches produced identical sensor and observed source records. There were 190,710 contacts, of which 142,812 survived erasure. The reader never sees the delay selection.

| Reader on either shifted arm | Contradictions | Mistaken singletons | Withdrawn, all | Withdrawn, mistaken | Released | Wrong after release |
|---|---:|---:|---:|---:|---:|---:|
| Assume every launch arrives on schedule | 125 | 149 | 644 | 11 | 11,762 | 138 |
| Allow a blocked flight on a blank tick | 0 | 0 | 0 | 0 | 75,916 | 0 |

The second reader allows the incoming slot to be empty even if a packet launched 15 ticks earlier. An observed arrival still requires an exact flight link. The true history remains feasible because every shifted flight is blocked. This relaxation costs coverage even with standard travel times, giving 106,883 correct answers instead of 115,782 on the original 165,335 contacts. It would need revision if a shifted packet could arrive through another open gate, wait in a queue or be recorded at an incorrect time.

## Decision accounting

The observer propagates the pilot’s 32-state masks with flight links and two-tick pole continuity. A first unique source is provisional until 15 more ticks elapse or the recording ends. A 16-tick link leaves only 14 additional ticks in which to first resolve its source in the 31-step window. Pending answers remain subject to withdrawal through their deadlines. A contradiction disables inference **before** any answer for that tick, withdraws outstanding answers and locks the reader for the rest of that preparation. Finalized answers remain scored. No contradiction is treated as successful recovery.

In the tables, issued = released + withdrawn, and seen = issued + declined + disabled. Disabled includes unanswered contacts pending when the reader stopped. The observer sees only surviving bearings, local changes and its declared delay. Source, time and correctness labels are confined to scoring. Counts across ticks of one preparation are dependent.

Run in this directory in a Conda-enabled Command Prompt, using the same SAMPLES directory as the NGI 22 pilot.

~~~cmd
conda activate torment
node jitter.mjs "%SAMPLES%"
~~~

Add --write to regenerate both CSV files. The unmodified kernel and Lab are read only.
