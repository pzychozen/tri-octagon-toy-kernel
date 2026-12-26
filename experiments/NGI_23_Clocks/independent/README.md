# NGI 23 · When each end keeps its own time

**A lower observer could determine some upper departures even when several clock phases remained possible.** On 128 paired simulations with separate gate calendars and different rates, 16,248 raw lower contacts occurred. Tracking 36 possible upper schedules resolved 11,111 departure pins correctly, left 5,137 unresolved and made zero incorrect calls. No upper phase was unique in that reader's surviving candidates. This measures the departure pin of a heard return. It does not recover which sender originated it, its meaning, or a complete upper trajectory.

## Independence and the remaining shared assumptions

Pair lower seeds 35100–35227 with upper seeds 45100–45227 in order. These are separate precomputed native evolutions with the same equations and parameters. No observations feed back into either evolution. Lower sample time is the reference. Sampling the upper trace faster or slower changes its update count relative to the lower one. Physical simulation time and signal transit are still measured on a common discrete grid. Each message travels exactly **15 lower ticks**, the pin indices and axes are registered, and the trials share a start boundary. Early and late contacts can differ between schedules. This is a simulation of relative rate error, not an asynchronous network or a physical experiment.

For lower tick k, let the upper sample be k + b(k). The clean control uses all 5,000 samples. The other cases use 4,960 ticks so every upper index stays inside its recording, without wrapping. The deterministic random draws for offset, drift direction, jitter and erasure use separate arguments of the supplied mixer.

* **sync** uses zero offset. The calibrated NGI 22 listener and four-sign-pair reader reproduced 28,383 of 30,909 departures and 22,618 of 27,852 under 10% lower loss. Only 61 pairs had visible contacts in this condition.
* **shift** hides a constant b in 1–11. **drift** adds ±floor(k/240) with a fixed unknown direction. **jitter** adds a fresh signed one-sample step every 173 ticks. All three keep the gate calendar shared.
* **coDrift** uses precisely the same trajectories, offsets and drift as **drift**. This time the upper gate follows the upper sample index, too. Both ends can launch simultaneously. The separate replay uses the actual gate masks, Z bearings, 82° reach, local meeting flips and post-flip routing. It agrees with the original simulator on incoming pin and destination, contact and flip at all 320,000 lower opportunities in the synchronized control. Payload verdicts have no effect on this routing law.
* **gate1** shifts only the upper gate forward one tick. Both ends then open on even ticks. Flights arrive on odd ticks when both are shut. All 128 pairs produced **zero** lower contacts. Every possible upper recording in this control looks the same to this reader. There is no recovery percentage to report.

## Results

Counts are correct calls, wrong calls and unresolved calls among surviving eligible lower contacts. Unresolved includes any release blocked by a contradiction before the deadline. Each row is a pooled event count. Repeated contacts in a preparation are correlated.

| Upper clock | Lower loss | Reader | Heard | Correct | Wrong | Unresolved |
|---|---:|---|---:|---:|---:|---:|
| Hidden constant | 0% | Fixed unknown offset | 27,487 | 21,038 | 0 | 6,449 |
| Drift | 0% | Lower calibration | 34,140 | 11,166 | 254 | 22,720 |
| Drift | 0% | Schedule bank | 34,140 | 23,658 | 0 | 10,482 |
| Drift + separate gates | 0% | Schedule bank | 16,248 | 11,111 | 0 | 5,137 |
| Drift + separate gates | 0% | Bounded slip | 16,248 | 9,888 | 0 | 6,360 |
| Drift + separate gates | 10% | Schedule bank | 14,625 | 7,857 | 0 | 6,768 |
| Drift + separate gates | 10% | Bounded slip | 14,625 | 4,583 | 0 | 10,042 |
| Jitter | 0% | Schedule bank | 34,238 | 22,207 | 79 | 11,952 |
| Jitter | 0% | Bounded slip | 34,238 | 19,377 | 0 | 14,861 |
| Jitter | 10% | Bounded slip | 30,850 | 10,485 | 0 | 20,365 |

**A wrong model can remain confident.** On jitter pair 35119 / 45119, the schedule bank reported B for the contact at 186 after observing through 200. The correct pin was A. The reader never encountered a contradiction in that run. Across jitter, all 541 apparently unique phases at zero loss in the schedule bank were wrong. In each tested condition where the unknown timing family contained the truth, no unique upper phase was reported. The relaxation can preserve extra candidates, so this observation gives no impossibility theorem for richer readers.

## What the observer sees

At an eligible surviving lower contact the reader gets local time, bearing, instantaneous meeting change bit and the normalized labelled incoming triad, including rejected packets. Only the calibrated control additionally uses the normalized local triad. A hidden erasure removes the whole contact. The reader gets no absolute pole sign, upper sensor record, departure ledger, seeds, packet scale, erasure flags or true offset. The oracle comparison alone is supplied the upper macro phase. Truth is used separately in grading.

The lower change bit resolves the incoming destination d. For each candidate upper phase, the NGI 22 cone test checks whether the signed areas of the normalized packet and the macro direction permit a positive upper Z in the putative launch sector. The two possible departure pins are d + p modulo three for upper post-sign p = ±1. The observer carries both pole signs. At row t it links the lower contact at t−30, the upper event at t−15 and the visible lower arrival at t. At a missing opportunity it allows an unknown route and, when causally possible, either pole change. It propagates candidate histories forward and prunes each answer using at most seven more even rows, through t+14. It releases only when every remaining history agrees. No future conflict retracts an earlier mistake.

The fixed reader carries 12 constant offsets. The bank carries 12 offsets × 3 rates with known 240-tick boundaries. The bounded-slip reader (`slew`) lets the unknown offset change by −1, 0 or +1 at every two-tick step. Thus it admits both drift schedules and the unseen jitter. It pays for this flexibility with more abstentions. The readers conservatively ignore additional phase constraints from gate visibility. The pins control omits packet evidence. The registered control assumes zero offset.

## Reproduce

From this directory in a Conda-enabled Command Prompt using Node 24.2 or later, run the following. The final step checks all three saved tables. Add `--write` to regenerate them.

~~~cmd
conda activate torment
set "SAMPLES=%TEMP%\ngi23-%RANDOM%"
python -B ..\pilot\prepare23.py "%SAMPLES%"
node drift.mjs "%SAMPLES%"
~~~

[Code](drift.mjs) · [Summary](summary.csv) · [By preparation](results.csv) · [First wrong call in each affected run](first_errors.csv)

In the tables, `blocked` counts returns with no supported history left and `conflicts` counts affected preparations. `active` counts preparations with surviving contacts. Phase uniqueness is measured only for fixed, bank and slew. `fail=-1` means no contradiction. Pin codes 0, 1 and 2 mean A, B and C. This is numerical evidence for an added observer. No kernel change or Lean verification is implied.
