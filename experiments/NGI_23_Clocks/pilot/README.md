# NGI 23 pilot replay

The upper observer is blind. At a surviving lower contact the reader receives a bearing, a local normalized triad, the instantaneous change bit and, when available, a normalized packet. No erasure flags enter the reader. The raw arm can inspect rejected packets. The accepted arm still gets the local contact measurements for a rejected packet.

The source is the supplied NGI 23 pilot, adapted to import the local NGI 18 and 22 modules directly. The inverse diagnostic was extracted from NGI 22's `rewind.mjs`. The model runs in the existing 047 exchange simulation with 30° start, 0.84 scale, 82° reach, a 12-tick period and 15-tick transit. All added inference is external. No recurrence or saved run changes.

## What survived

With up to 14 extra ticks, the unrestricted reader answered the following upper departure questions correctly. It abstained on every remaining **visible** return. The denominator for each departure count is the number of returns that survived that mask.

| Group | Active / prepared | Clean | 10% nominal erasure | Odd + even parity after a 12-tick outage | Exact reversals located in outages |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original | 128 / 256 | 122,567 / 128,069 | 100,175 / 115,079 | 46 + 59 of 125 | 0 / 376 |
| Fresh | 67 / 128 | 64,270 / 67,136 | 52,453 / 60,540 | 30 + 27 of 66 | 0 / 202 |
| Split | 61 / 128 | 28,383 / 30,909 | 22,618 / 27,852 | 12 + 15 of 57 | 0 / 114 |

The rows above use raw packets. The accepted-only arm resolved just 3 of the 125 original outage parities. The scorer knows which gaps contain deliberate losses. The reader evaluates all gaps. A bounded gap needs visible contacts on both sides and time for the later round trip. A targeted outage starts at a sampled eligible contact. Its bounding contacts can be farther apart than 12 ticks.

For split seeds 35101 and 45101, the one-contact loss at 1508 remained ambiguous at 1538. At 1540 only a reversal was feasible. The grader found a rejected packet. This deduction recovers a change without recovering its contents. The six-observation witness assumes three resolved upper exit constraints from a calibrated reader.

**Failed controls matter.** Trusting silence after just one erased contact caused 10,402 wrong accepted-only calls with only two conflicted streams in the original cohort. Applying the full-magnitude inverse after splitting the oscillator seeds gave 793 wrong calls, 985 abstentions and 29,131 correct. The inverse is kept separate from the route reader.

## Interpretation

Original seeds run from 15100 and 25100, fresh from 35100, each spanning 128 indices. Split uses the fresh lower seed and a second, independently evolved upper trajectory from 45100 at the same index. Both clocks still share their schedule and pin registration. Fresh and split reuse lower histories. Random erasure masks are nested across rates. Treat these as matched comparisons.

At even row t the four possible sign pairs refer to the lower sign at t − 30 and upper sign at t − 15. The pilot assumes the initial lower launch at tick 0 is absent, as in the replay inputs. It allows a hidden lower reversal from row 46 onward. A forward pass keeps feasible transitions. A bounded backward pass prunes those with no continuation up to the deadline. At a visible return, a unique upper post-sign p resolves its launch as j = d + p modulo 3 for arrival pin d. If the earlier observed lower launch b equals d, the upper pre-sign must equal the lower post-sign. This follows by considering a flip and a hold separately. The clean original, fresh and split runs supplied 33,982, 17,649 and 6,376 direct checks of this identity.

For consecutive visible contacts r and e, the parity test compares the sign after r (inferred by r + 30) with the sign before e (after undoing its observed flip, inferred by e + 30 + wait). An odd answer implies at least one hidden reversal. Even includes zero. Two consecutive silent opportunities can hide opposite changes while preserving both endpoints in the relaxed route model. Feasibility here does not establish an alternative full physical trajectory.

## Replay and independent checks

From this folder in Command Prompt with Node 24.24 and the project environment, write outputs into a fresh directory.

```bat
conda activate torment
set "PILOT=%CD%"
set "REPLAY=%TEMP%\ngi23-%RANDOM%-%RANDOM%"
python -B prepare23.py "%REPLAY%\samples"
cd /d "%REPLAY%"
node "%PILOT%\gaps.mjs" samples original
node "%PILOT%\gaps.mjs" samples fresh
node "%PILOT%\gaps.mjs" samples split
node "%PILOT%\audit.mjs" samples
```

The cached-input and newly generated 512-input replays produced byte-identical results for all 21 tables. The handoff supplied aggregate numbers and source code. The byte comparison is between these two local runs. The pilot's short synthetic checks compare 2,558 masks against full enumeration. A separate audit rechecks accounting across 67,584 seed rows and all 396 aggregate rows. It also explicitly enumerates possible hidden destinations and upper launches and propagates each candidate forward to three deadlines. All 581,070 checked masks agreed across ten selected runs, two packet arms, and clean, single, 10% and turn loss.

Start with [original](original.summary.csv), [fresh](fresh.summary.csv) or [split](split.summary.csv). Each group also has per-seed rows, time-to-recovery records, example hidden flips and gaps, same-pin identity counts and the inverse diagnostic. The rule `any` allows unannounced reversals, `once` grants the one-fault bound, `trust` assumes complete observations and `link` adds a simulated comparison of successive visible pole orientations. That comparison is an extra sensor. Zeros in inapplicable fields are placeholders.

Importing `gaps.mjs` performs no experiments or writes. Use `experiment(folder,seed,otherSeed)` for the simulated record and `observe(exp,seed,kind,arm,access)` for surviving signals and decoded observations. Pass only `obs` to `stream(obs,'any',[0,2,14])`. Use `score(exp,obs,mask)` only after the reader has committed to its answers. Keep `access=false` to avoid the extra comparison.
