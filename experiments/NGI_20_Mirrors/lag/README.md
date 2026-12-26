# NGI 20 · Can two successive returns supply a phase reference?

**In the recorded arithmetic, yes for a constant offset. The comparison is exceptionally sensitive to drift.** This observer reuses one triad at successive returns. It is a control for the separate simultaneous mirrored-pair experiment. It needs the previous complex overlap, a validity bit and a timestamp. It requires no extra oscillator, launch or knowledge of the sender's phase.

## Rule

Use the NGI 19 guarded route with 15 ticks in flight, origin 30°, and the same actual delivered contacts for all arms. At arrival tick t let x be the current unit signature and m the incoming unit payload. Compute h = x* m, where * means conjugate transpose. Check the 047 relative shape and parity screens (squared overlap at least 0.99 and half-turn-corrected squared overlap at least 0.995). For consecutive contacts that both pass, separated by at most 24 ticks, accept the current packet if

    |arg(h_current · conjugate(h_previous))| ≤ τ.

Every contact replaces the previous observation even on failure. A decision can occur only on the second or later arrival. The product cancels a constant complex phase rotation applied to the incoming stream, including a foreign stream. The change in the rotation angle between arrivals remains in the measurement. This concerns a complex phase offset on packets only. It does not rotate the folded shell.

We selected τ as the 99th percentile among 11,308 qualifying genuine pairs on seeds 10100–10227, giving **0.000001449972°**. The control uses the 99th percentile of the absolute change in |h| on the same pairs (0.000637909). No foreign data entered either fit. Both tests use identical packets and pairing rules.

## Recorded outcomes

Seeds 14100–14227 produced 76,059 contacts across 124 active calendars and four empty ones. We substituted complete streams from seed XOR 1 or a cyclic offset of 47 at identical launch times. The reader sees no seed labels. Counts refer to accepted **current** arrivals in overlapping pairs. All comparisons are on correlated synthetic trajectories.

| Test | Own | Neighbour | Offset 47 |
|---|---:|---:|---:|
| One arrival, shape and parity | 12,944 | 9,275 | 9,792 |
| Two consecutive passes | 12,826 | 9,158 | 9,669 |
| Pair plus change in magnitude | 12,709 | 9,119 | 9,627 |
| Pair plus phase advance | 12,718 | 77 | 99 |
| Pair plus phase advance after +90° | 12,718 | 77 | 99 |
| Pair plus phase advance, tolerance 0.0001° | 12,826 | 4,353 | 4,698 |
| Pair plus phase advance, tolerance 1° | 12,826 | 9,158 | 9,669 |

Every +90° phase decision equalled its aligned counterpart. Yet even the strict phase test let at least one neighbouring packet through on 26 of 128 calendars. A common offset increasing by 0.1° per tick or independent pseudorandom phases across the full circle yielded zero passes from any source. Adding independent uniform phase errors of only ±0.00001° around +90° left 1,744 genuine passes and 160 neighbouring passes. This precision dependence limits the diagnostic. The stricter test cannot establish source identity.

## Opportunity cost

Of 12,944 genuine single-contact candidates, 118 had a failed preceding contact and 108 further pairs failed the phase criterion. Among genuine candidate pairs, the median separation was two ticks, the 90th percentile four and the maximum eight. The 24-tick expiry excluded no additional candidates. Qualifying an isolated single packet after a reset is impossible under this rule.

For a short-burst diagnostic, reset the reader at each possible start of four consecutive deliveries. Each arm inspects all four arrivals. Among 75,687 overlapping windows, 13,188 had at least one genuine shape-and-parity pass. The adjacent-pair baseline detected 12,990 and the phase rule detected 12,893. Thus 198 opportunities disappeared from requiring a pair and 97 more from phase filtering. The first accepted genuine packet arrived on average 2.85 ticks after the window opened among detections. The same phase rule accepted foreign data in 131 neighbouring and 169 offset-47 windows. These retrospective windows assume the reader starts empty. They do not test mixed senders or actual spring wake-ups.

## Replay

Use a Conda-enabled Command Prompt here after generating the NGI 19 calibration and holdout recordings as described in [the original report](../../NGI_19_Attention/README.md).

~~~cmd
conda activate torment
node advance.mjs "%SAMPLES%"
~~~

Append --write to regenerate [fit](fit.csv), [per-seed counts](by-seed.csv) and [totals](summary.csv). The script checks NGI 19's original shape and absolute counts, exact +90° decision agreement and candidate accounting. No state changes feed back into TORMENT, the contact schedule or the Lab.
