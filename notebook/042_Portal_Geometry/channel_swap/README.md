# 042 · Can B tell when channels 0 and 2 trade places?

**Yes, on the first free tick.** Swapping both B and its unturned twin reversed the log-ratio contrast at the cut while preserving the norm, signed product and starting memory. One update later, both the signed product and memory distinguished the orders. The memory response kept its sign and grew **5.02-fold at tick 23** relative to the original order. Across 96 original and 96 fresh signed cases the per-case factor ranged from 5.017 to 5.022. This is a property of the tested preparations.

![Paired signed product and memory after the swap](paired.png)

## The channel coefficients explain the split

I used the [historical engine](../originals/portal_geometry.py), the 64-tick write and [mask 2](../carrier_study/README.md). Only relative magnitudes survived the reset. Both links stayed off. I swapped complete complex values once, keeping channel parameters, wiring and A's sign labels fixed.

For $P(x_0,x_1,x_2)=(x_2,x_1,x_0)$, the graph term, cubic term and mean-phase correction all commute with $P$ on these states. The channel-specific linear term in the onsite update has $\epsilon=0.05$ and $k=(1,1.08,1.24)$. Thus the free step satisfies

$$
F(Px)-PF(x)=0.012(-x_2,0,x_0).
$$

The product $J=\operatorname{Im}(x_0\overline{x_1}x_2)$ is invariant under the swap itself. Memory uses the **updated** product, $M_{t+1}=0.99M_t+0.01J_{t+1}/(1+|J_{t+1}|)$. For these states the ordering changes that next product.

## Separate the turn from the swap

The first two columns are medians of (B − its own twin) × A's turn sign on the original grid. The final column shows the raw unturned twin shift, swapped minus original, without turn signing.

| Free tick | Original ΔM | Swapped ΔM | Raw twin shift |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | −5.608 × 10⁻¹⁴ | −1.235 × 10⁻¹³ | +1.956 × 10⁻⁷ |
| 21 | −2.054 × 10⁻¹³ | −1.026 × 10⁻¹² | +2.381 × 10⁻⁶ |
| 23 | −2.050 × 10⁻¹³ | −1.029 × 10⁻¹² | +2.391 × 10⁻⁶ |
| 256 | −2.120 × 10⁻¹⁴ | −1.084 × 10⁻¹³ | +2.528 × 10⁻⁷ |

The twin alone reacts strongly to being swapped. After subtracting it, the turn-dependent memory responses remained distinct in every case at ticks 1–256. **Neither crossed the original 10⁻⁹ threshold.** The distinction is numerical and does not establish independent decoding from memory alone.

An independent 50-digit complex replay from the recorded cuts found a minimum post-cut memory separation of 1.71 × 10⁻¹⁴. The largest discrepancy in that separation against the historical engine was 1.05 × 10⁻¹⁵ or less. The replay starts from double-precision cuts. The [precision log](precision_log.txt) covers both grids.

## Does the swap move the peak?

**Yes. The original memory response peaked at tick 21, the swapped response at 23 and their maximum separation at 24.** I checked the absolute maximum of each trace separately in every signed case. On both grids, all 49,152 post-cut comparisons had the same sign in both orders and a larger absolute response after the swap.

| Trace | Direct subtraction in the two CSV files | 50-digit replay from the recorded cuts |
|---|---|---|
| Original | 191 at 21, one tie at 21 and 22 | 192 at 21 |
| Swapped | 192 at 23 | 192 at 23 |
| Swapped minus original | 140 at 24, 43 ties at 23 and 24, nine at 23 | 192 at 24 |

For separation, the smallest lead over the runner-up in the replay was about 5.45 × 10⁻¹⁸. Direct subtraction of the stored memories can obscure that margin. I kept all tied maxima in the audit. The replay uses the small differences computed before conversion to double precision. These ticks describe the prepared cases and the specified controls. The two-tick shift measures a change in the peak of the response, while both responses start at tick one.

[Audit by trial](peaks.csv) · [Per-grid counts and margins](peaks_log.txt) · [Interactive tools in the lab](../../TriOcta_Lab/PORTAL.md#channel-swap)

## Paired traces

[Original cases](original_traces.csv) · [Fresh cases](fresh_traces.csv) · [Original medians](original_medians.csv) · [Fresh medians](fresh_medians.csv) · [Notebook](../README.md)

In each trial file **normal** and **swapped** subtract the appropriate twin. **change** subtracts normal from swapped. **twin_shift** is the raw control. All trial differences retain their original signs. Each no-turn control appears once for each sign. The medians and plot use the 50-digit replay and the table's sign convention. Gain is the median of per-case ratios.

From **042_Portal_Geometry** in Command Prompt, run

~~~bat
conda activate torment
python -B channel_swap\run_swap.py
python -B channel_swap\verify.py > channel_swap\precision_log.txt
python -B channel_swap\peaks.py > channel_swap\peaks_log.txt
python -B channel_swap\plot.py
~~~
