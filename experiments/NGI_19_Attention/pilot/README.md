# NGI 19 · Local pilot audit

The supplied replay reproduced the reported packet and read-window counts. This is a read-only observer on recorded trajectories. Its shutter chooses which existing contacts to inspect. An absent contact gives it no inspection opportunity.

## Packet checks

The original 160 runs at g = 0.6625, delay 15, gave 16,352 identical genuine matches with side, verdict and local cue routing. Contact counts were 188,647, 110,929 and 110,884. The 64 controls at g = 0.6600 gave 24,064 matches per route. The original audit against NGI 18 matched.csv passed. The cue is Q = (2C − 1)² where C is common-mode power. Its threshold is 0.99. It selects a lower-pole target only at a legal meeting. Genuine matches are scored separately by squared complex overlap.

On the 128 fresh runs at delay 15 the side rule lost 71 matches, all on seed 8166. Verdict and cue each accepted 188 on this seed despite different last flips, at 462 and 454. Their totals across all fresh runs were 12,552 each. At delays 13 and 17 the cue lost/gained 6/8 and 10/9 relative to verdict. A local cue cannot certify a genuine payload. On the original verdict calendars using Q alone as an acceptance test would miss 422 genuine matches and promote 298 failures.

## Timing a paid read

First 64 side-route contacts only. Each eligible calendar contributes 48 overlapping four-contact bursts. The neighboring-seed control supplies foreign signatures at the same launch ticks. Comparisons include all reads after detection. The periodic last offset is an exploratory comparator.

| Delay | Eligible calendars | Detectable bursts | Periodic first | Periodic last | Mean over offsets | Cue with or without deadline | Extra reads at deadline | Extra foreign acceptances |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 13 | 100 | 2,886 | 1,405 | 1,476 | 1,363.875 | 1,422 | 15,744 | 2,168 |
| 15 | 98 | 2,685 | 1,314 | 1,348 | 1,268.625 | 1,315 | 15,456 | 2,128 |
| 17 | 88 | 3,078 | 1,488 | 1,516 | 1,458.125 | 1,503 | 11,184 | 2,284 |

Deadline reads added zero genuine detections at every tested delay. At delay 15, all-foreign traffic passed at least once in 4,656 of 4,704 cue-with-deadline scenarios. Those scenarios reuse 98 calendars. The comparison neither establishes provenance nor measures energy. Different delays select different eligible subsets.

## Reproduction

Use a Conda-enabled Command Prompt in this directory. Set SAMPLES to the folder of 5,000-step binary recordings prepared in [NGI 19](../README.md), including seeds 8110 through 8237.

~~~cmd
conda activate torment
python -B verify.py "%SAMPLES%"
~~~

[verify.py](verify.py) independently reconstructs the 30° calendar and all three routes in Python. It compares the full tick lists for contacts, genuine acceptances, meetings and flips with the [NGI 18 observer](../../NGI_18_Encounter/observer.mjs) via [events.mjs](events.mjs) for 608 seed-delay pairs. It also checks 480 read-window fields against the archived pilot tables. The verifier allows a tolerance of 10⁻¹² for the four floating-point overlap scores from seed 8166. Tick lists and counts must agree exactly.

[Verified totals](verified.json) · [Original pilot](study.json) · [Delay 13](fresh13.json) · [Delay 15](fresh15.json) · [Delay 17](fresh17.json)
