# NGI 05 · Independent check of the recorded calibration

**Every recorded choice reproduced.** The 120° receiver changed on rounds 1, 6, 7 and 11. The same count rule on new preparations gave the recorded shape, angle of 89.819213° and aspect ratio 1.740832. The search compared simulated copies within each round and retained two real parameters. This establishes that the calibration works on these trials. The separate [continuous investigation](../continuous/) asks whether a single clock can improve while protecting what it already stores.

## What actually decided the result

Each candidate received 1,536 presentations. The choice used the first minimum error count, listing the incumbent first. Ties on rounds 5, 10 and 12 preserved the incumbent. On round 11 options 2 and 6 tied below the current cost. Option 2 came first and won. Fresh preparations between rounds preclude interpreting the cost sequence as a learning curve on one clock.

| Round | Incumbent errors | Winning candidate | Winning errors | Internal angle after selection |
|---:|---:|---:|---:|---:|
| 1 | 598 | 3 | 515 | 92.204228° |
| 6 | 518 | 6 | 514 | 88.451964° |
| 7 | 518 | 5 | 512 | 90.313054° |
| 11 | 514 | 2 | 513 | 89.819213° |
| 12 | 512 | 0 | 512 | 89.819213° |

An independent check across **all 2,688 scored candidates** in 32 searches found exactly 512 errors in the first two presentations combined for each candidate. At a fixed start the four target pairs balance both answers to the first cue. Once that first answer is fixed, each possible second target appears equally often. With nonblank outputs and a teacher accessing one target at a time, both inputs therefore contribute two misses per four histories. This gives 128 × 4 = 512 misses. **All discrimination among candidates came from revisiting the first cue.** For example, round 1 saved 83 errors on that revisit.

The [recorded decisions](decisions.csv) contain measured cost and reassigned cost vectors. In round 1 of the shuffled control the chosen option, 6, had 566 measured errors and was credited with 515. Across [12 paired calibration seeds](seeds.csv), the median absolute miss from 90° was 0.154771° with correct attribution and 27.378567° after reassignment. The optimizer never receives the angle.

## Frozen receiver on independent starts

A case must answer both signs on both cues before and after changing a single association. The 2,048 branches share 128 preparations and 1,024 teaching histories. They are dependent observations. The clean columns use 4,096 updates per hold. Jitter uses **128** per hold with independent errors on four probes reused before and after the edit. No storage noise was added.

| Geometry | Clean successes | Lost untouched sign after correct training | 1° cue jitter successes |
|---|---:|---:|---:|
| Original | 1,188 | 512 / 1,700 | 1,148 |
| Rigid turn | 1,196 | 512 / 1,708 | — |
| Shuffled calibration | 1,201 | 503 / 1,704 | — |
| Calibrated stretch | 2,046 | 2 / 2,048 | 1,972 |
| Local contraction | 2,048 | 0 / 2,048 | 1,616 |
| Known perpendicular solution | 2,048 | 0 / 2,048 | 1,984 |

[All 32 conditions](holdout.csv) also reproduce the transfer failures. On the 139° pair, using the 120° setting gives 804 successes versus 829 with an unchanged reader and 2,048 after refitting.

### Where the two calibrated losses came from

For unit cue directions \(u,v\), the gain is the projection \(g(v)\) of the balanced cross term onto \(v\). A correction on \(u\) gives the exact immediate prediction

\[
g'(v)=g(v)-2 g(u)\langle u,v\rangle.
\]

In these runs the inner product is 0.0031553193. A strong response on the edited cue shifts the weak response by about 0.02096, enough to cross zero. The predicted immediate values and the independently measured values **4,096 updates later** differ by less than \(3\times10^{-15}\) on both losses. The evidence points to the correction itself.

| Group | Corrected cue | Edited gain before | Other before | Predicted other | Other after hold |
|---:|---|---:|---:|---:|---:|
| 56 | Y | −3.321611 | −0.013586 | +0.007375 | +0.007375 |
| 124 | X | +3.321611 | +0.013036 | −0.007925 | −0.007925 |

[Both traces](misses.csv) use zero-based group and cue indices. With this rule a sufficient immediate protection test is \(|g(v)|>2|g(u)|\,|\langle u,v\rangle|\). It says nothing about later dynamics. Treating this inequality as an online veto would require the other direction or measurement, an extra information channel.

### Local control

In the archived [continuous warmup and editing schedule](stream.csv), feedback-gated and unconditional contractions both reached 8,192/8,192 clean edits. Their maximum aspect ratios were 4,096 and approximately 1,025. The pre-calibrated setting reached 8,189 and the unchanged receiver 6,149. An explicit cue-indexed two-slot control passed every edit. Those clean scores alone cannot demonstrate that the error content caused the local improvement. They motivate a bounded shape and a test preserving a previous association throughout adaptation.

## Independent method and reproduction

[simulate.mjs](simulate.mjs) receives only the pinned shell JSON. It obtains panel weights from the registered face normals, reimplements the supplied random schedule and advances both complex triads independently under the free 042 update. For this Z-only experiment with gain zero the channel equations never read counter, h, v, z or accumulator. The replay projects them out and makes no claim of reproducing those unused observables. The two held-out signs are read without mutation. Each wrong lesson reflects the measured cross term by rotating the first face, then both advance.

The detector computes the balanced complex product directly. It reconstructs both components separately from all three panel powers for **5,068,756** evaluations. The greatest difference was \(3.98\times10^{-15}\) or less. The smallest absolute real response was \(2.77\times10^{-6}\) or greater, clear of the \(10^{-10}\) abstention threshold. The direct route tests the observation identity and never sees targets.

[compare.py](compare.py) reads the ZIP in memory, checks five nested manifests covering 523 overlapping SHA-256 entries, verifies the standalone HTML byte-for-byte, and checks all 84 embedded viewer steps. The archive has 136 members. The simulator runs without consulting any archived code, scores or learned shapes. The archived files are used to evaluate the replay.

The [audit](audit.json) compares 96 recorded rounds including all 672 candidate costs, 24 seed outcomes, 1,536 local corrections, 40,960 individual branches, 32 holdout summaries, 512 sequence records and four stream summaries. Every discrete field matches. The largest branch gain difference was below \(4.2\times10^{-13}\). The largest diagnostic difference, \(2.11\times10^{-8}\), occurred in the aspect of a rigid turn. Its exact value is one. The independent formula uses singular values to avoid cancellation near circular shapes. Absolute tolerances are \(10^{-10}\) for continuous fields and \(10^{-8}\) for aspect, relaxed to \(4\times10^{-8}\) near aspect one. [Discrepancies beyond tolerance](differences.csv) contains the header only.

## Optional comparison with the original handoff

The historical ZIP and companion HTML file are external inputs. The rest of NGI 05, including [the continuous simulation](../continuous/METHODS.md), runs without either file. The recorded comparison is available in [audit.json](audit.json).

If you have both originals, substitute their paths below and run from this directory with Node 24 and Python 3.11. The checkout must contain commit `fe00eb9935ff9995c86b73e4d09910d87ce40cc9`. The script reads geometry from that commit and regenerates only the local replay outputs. Supply `--repo` to select another checkout.

```bat
conda activate torment
python -B compare.py --archive "path\to\NGI_Codex_Handoff_05.zip" --viewer "path\to\Clock_alignment.html"
```

The check certifies the supplied numerical replay within the stated tolerances. It does not establish spontaneous adaptation, physical transmission, generalization beyond these schedules or any native-kernel theorem.
