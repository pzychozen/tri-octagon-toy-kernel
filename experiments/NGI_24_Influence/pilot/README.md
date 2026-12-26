# NGI 24 pilot and independent check

Two arrivals through A can identify a remote reversal. On the shifted lower-search benchmark, guarded pin comparisons recovered **11,269 of 12,254** returning routes with an upper reversal. Adding registered packet geometry brought that to **11,961**. Neither reader issued a false confirmation on this benchmark. The event being confirmed is a pole reversal on a returning route. These measurements cannot establish that a particular message was understood.

## Seed 35103

[The 33-tick trace](witness.json) starts at tick 333. Its lower clock records destinations B, blank, C at ticks 333–335. With 15 ticks of flight each way it hears A at both 363 and 365. Before the upper launch at 348, the inferred sign was negative. Before 350 it was positive. Because there was no lower launch at 334, the upper pole could not flip at 349. Only at **365** does the lower reader identify the reversal at **348**. Grading confirms the change from −1 to +1.

Each frame separates the lower reader's `local` observations and deductions from upper `truth` at that tick. The trace uses 0, 1, 2 for A, B, C and null for an absent value. The observer does not receive `truth`.

## Pin inference

For known one-way delay D, the local launch at t − 2D scheduled target k. The current arrival at t uses pin d. The hidden remote launch at t − D used j = d + p modulo 3 with p the post-sign. It reversed the prior sign q exactly if j = k. If k = d, the nonzero p rules out a flip. Otherwise a flip forces p = k − d and a hold forces p = d − k in the two-sign representation. Both imply

```
q = sign det(u_k, u_d) = d − k   (represented by ±1 modulo 3).
```

Two distinct inferred signs certify the earlier reversal only if the intervening rows rule out unseen flips. A missing launch permits carrying the sign forward. A recorded launch with an unheard return clears it. Erasure of the local launch log invalidates that distinction.

| Earlier benchmark, 128 shifted starts | Correct | False |
| --- | ---: | ---: |
| Registered packet reader | 9,109 | 0 |
| Pin reader, at most two extra ticks | 8,674 | 0 |
| Pin reader, discard sign on ambiguous silence | 11,269 | 0 |
| Union of guarded pins and registered packet | 11,961 | 0 |
| Preserve a sign across every silence | 11,883 | 360 |

## Held-out controllers

The controllers trained at D = 15 on 128 seed pairs from 15100 and 25100, each at both initial offsets. The trial below uses 128 new pairs from 55100 and 65100, each at both offsets and delays 16–20. The 1,280 histories per policy reuse each seed pair across ten conditions. Each end can observe its local Z opportunities while closed. A supplied schedule staggers control decisions every 120 ticks. An individual movement costs 0.25 points.

| Gate policy | Returning reversals | Moves | Net points |
| --- | ---: | ---: | ---: |
| Fixed | 111,540 | 0 | 111,540 |
| Both alternate every 24 ticks | 43,694 | 532,480 | −89,426 |
| Lower searches until first contact | 223,489 | 198,300 | 173,914 |
| Contact-trained | 412,035 | 17,038 | 407,775.5 |
| Confirmation-trained | 401,327 | 1,828 | 400,870 |
| Confirmation-trained without training movement price | 425,100 | 53,800 | 411,650 |
| Shift after a silent block | 424,004 | 40,870 | **413,786.5** |

The priced confirmation policy moves only after a silent block with more local opportunities on closed ticks than on open ticks. All 18 fitted choices are identical under the unreliable sign proxy. The policy ignores the difference between hearing a return and verifying one. A separate implementation omitted the proof flag entirely and reproduced the movements and route results. These trials establish useful inference but provide no positive evidence of a choice requiring verification.

On the priced policy, the guarded reader certified 306,956 remote flips with zero false reports across both ends. An unguarded comparison made 67,659 false reports among 391,911. Using a one-tick-short lag in the two-tick reader produced 124,119 false reports among 249,705. Requiring the same deduction across all five lags identified 17,453 cases and declined 626,513. Agreement identifies a common earlier return, while its precise remote tick remains uncertain. This control retrospectively examines traffic generated with a known delay.

## Reproduction and audit

The supplied pilot was run twice on the same 768 prepared NGI 18 inputs. One run adjusted only the source import and reference paths. The reusable [module](listen.mjs) also isolates the command-line work and exposes its helpers. All four CSV files agreed byte for byte. No earlier study, saved run or native dynamics were changed. The pilot checks the existing NGI 23 schedule records in `route-seeds.csv`.

From this folder in Command Prompt with the project environment and Node 24.24, use a fresh output directory.

```bat
conda activate torment
set "PILOT=%CD%"
set "REPLAY=%TEMP%\ngi24-%RANDOM%-%RANDOM%"
python -B prepare24.py "%REPLAY%\samples"
cd /d "%REPLAY%"
node "%PILOT%\listen.mjs" samples
node "%PILOT%\audit.mjs" samples
```

The four outputs are [19,712 histories](test.csv), [pooled results](summary.csv), [action weights](weights.csv) and [per-side comparisons](additional.csv). In the pooled results, use world `new`, lag 0 and begin 2 for the table above. Lag 0 means the aggregate over 16–20. Packet diagnostics ran only for `proof`, `search` and `fixed`, and their combined comparisons only on the lower side of `proof` and `search`. Unused fields are zero. The label `proof` denotes a short-delay experimental certificate.

[The independent audit](audit.mjs) reads the saved tables beside its own script and replays 128 earlier search histories plus all 1,280 held-out confirmation-policy histories. It packs the guarded reader's persistent state into **11 bytes per end**. Ten bytes hold up to 40 scheduled destinations including blanks, read before overwrite. One byte holds a sign and validity code plus a six-bit age. A sign expires after 40 ticks, the observed maximum confirmation wait. At all 14,080,000 endpoint ticks, old targets and attribution decisions matched an unbounded reference. The audit also compared per-history counts, wait totals, maximum wait, gate moves, contacts and effects. To regenerate the trace beside the script, pass `--write` to the audit.

The 88 bits count persistent reader state only. The externally supplied time and known fixed D address the ring. Simulation, flights, controller, runtime overhead and grading are separate. A longer gap can cause the bounded reader to abstain. No new oscillator or physical memory device is implied. The causal argument requires exact local launch records, a known pin convention, symmetric fixed flight time, one routed flight per end per tick and no additional reversal mechanism.
