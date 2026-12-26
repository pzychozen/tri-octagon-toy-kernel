# Matched initial axis control

**A single common starting axis erased all discrimination from D at the tested tolerance.** The other scores kept some selectivity. The strong unregistered result depends on how the clocks were prepared.

Use the current observer’s 15-tick flights unchanged. Before any flight, set δ to the difference between the host and other source’s tick-zero collective bearings. Rotate the other source’s first member by δ and its conjugate by −δ. Keep that offset fixed. No later values set or adjust it. This is a matched-source comparison, requiring initial information absent from the ordinary sender. It models a different starting bearing in the conjugate pair. It leaves the host’s Z schedule fixed. A shared transmission turn on both faces is a separate operation.

For an exact conjugate companion D = 2 arg(Σx) modulo a full turn. The two half-turn overlaps, before a common transmission rotation, are h and its conjugate. The paired real-square statistic therefore equals Re(h)². Under matched preparation it becomes Re(exp(iδ)h)². The script computes h directly from the original overlap and the two sums. Its independent formulas reproduced all per-seed unregistered D, shape + parity + D and pairedHalf counts for own, neighbour and offset 47, including redirected contacts.

| Seeds | Pair | D passes | Shape + parity + D | Shape + parity + paired half-turn |
|---|---|---:|---:|---:|
| 14100–14227 | Own | 76,059 | 12,944 | 12,944 |
| | Neighbour | 2,710 | 143 | 133 |
| | Neighbour matched | 76,059 | 9,275 | 9,107 |
| | Offset 47 | 74 | 32 | 22 |
| | Offset 47 matched | 76,059 | 9,792 | 9,664 |
| 15100–15227 | Own | 88,398 | 15,857 | 15,857 |
| | Neighbour | 2,386 | 142 | 105 |
| | Neighbour matched | 88,398 | 11,929 | 11,690 |
| | Offset 47 | 3,569 | 474 | 396 |
| | Offset 47 matched | 88,398 | 11,917 | 11,666 |

The largest D residual was 0.13510 rad for own and 0.13644 rad for either matched alternative, both below arccos(0.99) ≈ 0.14154 rad. All D values were defined. Adding D to the last column changed no counts. Opposite quarter-turns of a genuine pair, equivalent to constructing the conjugate after rotating one copy by 90°, lost every D and paired half-turn match. This control uses a correlated companion. Independent 042 mirrored receivers have different dynamics.

Run after reference.mjs from this directory in a Conda-enabled Command Prompt with SAMPLES set to the trace folder.

~~~cmd
conda activate torment
node align.mjs "%SAMPLES%"
~~~

Append --write to regenerate [the full ledger](align.csv). Empty maxResidual indicates no contacts. This is an isolated analysis of recorded observations.
