# NGI 06 · Selective edit replay

**One receiver pair sufficed for the two known lines.** The inner search and an independent calculation both met the clean normalized-gain targets on 8,192 consecutive edits across 128 streams. Neither protected the complete panel readings. This checks [item 1](../NGI_06.md) only.

## Reproduce

Use the full repository checkout. The linked NGI 05 files and Lab sources are included. In Command Prompt from this directory, run

```bat
conda activate torment
node reproduce.mjs
```

Node 24.24.0 took about 16 seconds for the supplied reference and 7 seconds for the independent checks on this machine. The script checks [source digests](sources.json) after CRLF normalization and trailing whitespace removal. It compares [the reviewed copy](reference.mjs) directly with the fenced block, checks [the function excerpt](reference-api.mjs) with the design import removed, and runs both child processes with read-only file access. Only the driver writes the local result files. The two controllers share the specified receiver, panels and starting designs.

The public layout puts the experiments inside the toy repository. Two pinned files changed only where they locate the Lab. The historical SHA-256 values were `d13767dba7544754a10175feff36c2d9e1cde59f12414b375b013953500a8d19` for the NGI 06 handoff and `e6b6671888a3cec7e624a77ef4cc95d4e475e970897e69feec52b2b782562b7e` for the NGI 05 receiver. The active manifest checks the included copies and is also used by NGI 07 and 08.

[All 12 reference rows](reference.jsonl) reproduced the reported counts. In that file `direct` means **turn only**. The full one-clock calculation is `analytic`. Its independently implemented counterpart is [closed.mjs](closed.mjs). It calculates the tangent of a half-angle by dividing the lengths of the difference and sum of the two unit directions. Multiplying those ratios before and after the old map gives the next stretch. It turns the outer face by aligning two planar vectors computed from the edited cue's powers.

## What changed

[Design 0, both lessons positive](first.json), editing X. Gains went from (+0.5, +0.5) to (−0.5, +0.5) and held for 4,096 ticks. The stretch went from 1 to 3.

| Probe | P0 | P1 | P2 |
|---|---:|---:|---:|
| X before | 3.321612 | 0 | 3.321612 |
| X after | 1.107204 | 1.107204 | 4.428816 |
| Y before | 3.321612 | 3.321612 | 0 |
| Y after | 3.321612 | 0 | 3.321612 |

At fixed energy the protected complex response is conjugated. P0 stays constant while P1 and P2 swap. On the edited line, with old raw real component $r$, the power changes are $(-4r/3,2r/3,2r/3)$. **Every clean search write** changed the last two protected powers and all three edited powers at tolerance $10^{-9}$. All six predicted values passed at every write. A [separate check](readback.json) reconstructed powers from face coordinates on 114,688 readings with maximum error below $3\times10^{-15}$.

## Timing and failures

[Stream totals](streams.json) compare post-write readings with request arrival (`start`), the instant just before turning (`write`), and a second measurement 16 free ticks after the turn against request arrival (`checkpoint`). The tolerance is strict absolute error below $10^{-9}$ on both targets.

| Clean controller | Additional elapsed ticks | Both gains | Both raw from arrival | Both raw across write | Both raw at +16 |
|---|---:|---:|---:|---:|---:|
| Inner search | 192,512 | 8,192 | 8,064 | 8,192 | 8,064 |
| One clock, immediate | 0 | 8,192 | 8,192 | 8,192 | 7,831 |
| One clock, matched wait | 192,512 | 8,192 | 8,064 | 8,192 | 8,064 |
| Either waiting rule after extra settling | 192,512 | 8,192 | 8,192 | 8,192 | 8,192 |

The 128 waiting failures were **exactly the first edit of each stream**. In stream 0, Y drifted from −3.1726084766 to −3.1726085448 during 46 ticks, then flipped to +3.1726085448. An extra 4,096 settling ticks per start removed the shortfall. Search used 4,096 waits each of 46 and 1 ticks. Both pairs advanced through that time. The matched one-clock rule uses this measured schedule only for the original alternating pair. The ordinary 16-tick gaps and 4,096-tick final hold add 655,360 ticks per active pair over all streams, excluding initialization.

[First traces](first.json) use zero-based indices. With uniform ±1° turn error, both waiting methods got 8,117 local sign pairs, zero strict gain pairs, and 114 streams with every intended +16 sign. The first sign miss was stream 2, edit 26. A requested reversal from −0.011938 reached −0.001511. The first avoidable four-line loss was design 0, mask 7, editing X. The ordinary rule gave (+ − − −) instead of (+ − − +). Privileged replay restored the last sign with ratio 0.144061.

## Attempts to falsify

* [Lesson order](learned.json) passed all 512 original and 512 reversed-order independent calculations after the hold. [Joint face turns, rotated cue frames and swapped input order](rotations.json) passed 80 cases per method.
* [Abstention](threshold.json) matters even with a unit input. A −$10^{-12}$ radian error changed a request starting at $r\approx1.01\times10^{-10}$ into $r'\approx-9.77\times10^{-11}$. Both gains met tolerance, but the receiver abstained even after 4,096 ticks. Score the actual sign too. The separate weak-input cases scale the queries only.
* [Gap sweep](gaps.json) tested 15 gaps in both senses and three frames. From identity, the prescribed search range $1\le q\le4$ covers 90° through about 126.87° on this branch. At 0.0001° the chord calculation passed six of six. At 0.0000001° its aspect reached about $1.31\times10^{18}$, with two passes, three refusals and one miss. The reference cosine formula produced invalid arithmetic in all six. Coincident and opposite lines cannot support this selective reversal for nonzero gains. The reference search still accepted all six coincident trials and missed the target in each. Guard collinearity and condition the map before committing.

## Information boundary

The [meter](audit.mjs) passes a signed cue, current reading and one corrective bit to teaching. At overwrite the old width is retired. The independent controller sees the two known axes, the current two-column map, the edit index and the edited line's three powers. Search additionally measures both analog phases. No expected sign sequence, future query, unturned twin or feasibility answer enters either edit. The four-line replay arm explicitly re-reads the later cues. The feasible-history filter selects the study population. The random stream for preparation 0 and that stream's request generator share the same initial seed, so the trials do not establish independence of random sources.

Each pair in the supplied implementation has 22 numeric face slots including two counters, two cached z values and two clamped m values, plus four map entries. Search instantiates another such pair. Trial bounds and phases are transient. Stored scoring targets, snapshots and exact-coordinate readbacks belong to the meter. These costs and checks concern standalone simulated receivers. No shell dynamics physically transports the trial result.
