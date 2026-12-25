# 035 · What happens when two trajectories share a clock?

[Notebook](../START_HERE.md) · [Discrete paper](Time_induced_symmetry_1.pdf) · [Continuous paper](Continuous_time_2.pdf) · [19 original plots](figures/) · [Derivations and corrections](checks.md) · [Data and reproduction](#data-and-reproduction)

Hilmir Frímann Halldórsson and ChatGPT 5.2 dated both papers 22 January 2026. This review of 24 December 2026 separates the historical figures from new calculations. The application and native triad were left unchanged.

**The most informative control was to keep the entire drive history and give both perturbed trajectories the same copy.** The peak gain fell from **1,211.78** to **2.61**. With individual phases it took only a 0.01352 radian difference, about 0.775°, to accompany the original burst. The phase difference peaked one update before the state separation.

![The original burst with a shared-phase control and a new high-gain sample between original grid points](phase_gain.png)

## Reconstructing the narrow band

I used [Equations 16–18](Time_induced_symmetry_1.pdf#page=10), ρ₀ = ρ* = 0.618, δ = 10⁻⁶, A = 1, ν = 0.08 and 12,000 updates. Gain is the maximum absolute separation divided by the initial gap 2δ.

**Assumptions.** The supplied material includes figures and equations. I inferred a 24 × 24 grid, linear in κ and geometric in ω, with E₀ = 0.24476 radians. The radial plot suggested a nearby value. I used the reported peak and image to refine the reconstruction. This is a fit to the supplied evidence. The original code or numeric arrays would determine the settings independently.

- **575 of 576** cell centers on the [refined map](figures/refined_phase_warp_gain_map.png) matched the reconstructed Viridis color index. The remaining cell was one index away. A linear ω grid matched 115. All three [first-crossing fits](figures/extracted_symmetry_break_boundaries.png) reproduce the printed coefficients at their stated precision.
- **Keep the grid indices.** The winning cell at zero-based row 17, column 18 gives κ ≈ 4.8260869565 and ω ≈ 0.1324095775. Entering the rounded values 4.83 and 0.132 from the [peak image](figures/delta_p%28t%29_kappa_omega_gain.png) gives only 60.63×. At the inferred cell the two states peak at step 72 and merge at the lower clip at step 102. Their subsequent separation is zero, which disappears on a logarithmic axis.
- **The band has exits.** At this ω the three neighboring κ samples give 12.08×, 1,211.78× and 6.46× in order. A first crossing says where a threshold was first reached on the grid. It cannot tell us that every larger κ still exceeds it.

## Three meanings of a recursive clock

The first paper uses a phase **offset** in its scan. Its later [Equation 29](Time_induced_symmetry_1.pdf#page=21) adds the warp to each phase **increment**. The [continuous paper](Continuous_time_2.pdf#page=3) changes the phase **velocity**. The distinction matters because offset differences can disappear the instant the states meet, whereas accumulated clocks can retain different phases.

| Same initial ρ pair and inferred peak parameters | Peak gain | Interpretation |
| --- | ---: | --- |
| External phase ωt | 1.000 | The largest gap was the initial one |
| Replay the unperturbed offset phase for both | 2.613 | Same phase sequence, including its slow and fast intervals |
| Each state computes its own offset | 1,211.778 | Historical scan equation |
| Accumulate the warp from a common zero phase | 1.579 | New unit-step control based on Eq. 29 |
| Accumulate starting at the two original offsets | 2.128 | Tests whether the different starting phases explain the contrast |

These measurements compare rules at one parameter point. The two accumulated runs are discrete controls. A separate smooth test uses the continuous equations below. The original [flat heatmap](figures/gain_heatmap.png) also changes ν, the cap, the horizon and the scanned variables. Replaying one central phase for both trajectories isolates a difference the two original pictures alone could not isolate.

## A stronger burst between the original samples

I retained the 24 frequencies and subdivided each κ interval. Each row reports the largest sample found at that resolution. I reran those four pairs at 80 decimal digits using the mathematical grid nodes.

| κ samples | Peak gain | Peak step | First clip | First equal | Frequencies reaching 100× |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 24 | 1,211.78 | 72 | 102 | 102 | 13 / 24 |
| 93 | 9,618.46 | 439 | 440 | 441 | 24 / 24 |
| 369 | **121,997.20** | **449** | **536** | 537 | 24 / 24 |
| 1,473 | 135,263.50 | 457 | 449 | 499 | 24 / 24 |

**I would use the 369-row case as the demonstration.** At κ = 2.588315217391304 and ω = 0.04531394264001462 the initial gap of 0.000002 becomes 0.2439944. At step 449 one state is at 0.26877776 and the other at 0.51277216. The first clip comes 87 steps later. The largest sample on the finest grid peaks after a clip. Keeping those labels separate matters. These are sampled finite-time gains, with no claim that a global maximum was found.

## The continuous paper meets Reciprocal Locks

I found a conserved quantity in the smooth interior equations. It gives a way to track how states move along different level curves, how the clock can stall, and when two nearby initial states can separate. [The derivation](checks.md#an-exact-interior-invariant) also explains why finite amplification and a positive asymptotic exponent need separate tests.

![The center and saddle share a clock-stall state. Their sampled linear spectra match the two reciprocal-lock regimes.](clock_spectra.png)

The illustration uses the inferred reference parameters, with the additional choices α = 2, warp center 0.618, and sampling interval one. The dashed curve passes through the saddle. At exactly the same ρ ≈ 0.60477228, one stationary phase gives a center and another gives a saddle. Small disturbances around the center rotate. At the saddle there is a growing direction and a shrinking one.

Try these in [Flow lab → Reciprocal locks](../TriOcta_Lab/FLOW_LAB.md#reciprocal-locks). Choose **Scan**, keep A = π and press **Baseline** to set the lock control δ to zero. Edit B, then use **Open in Modes**.

| Local flow | B in Reciprocal locks | Squared lock values |
| --- | ---: | --- |
| Center | 3.522490328692608 | 0.850516 ± 0.525949 i |
| Saddle | 4.793167749241715 | 1.739906 and 0.574744 |

Both pairs matched the existing lab's multipliers within 1.12 × 10⁻¹⁶. This is an exact correspondence of local spectra after choosing the sampling interval and mapping the trace. It does not identify the nonlinear flows, their parameters, or the TORMENT kernel.

## What I would bring into the clock

1. **Paired clocks.** Switch between external, shared replay, individual offset and accumulated phase. Show ρ, signed phase gap, phase advance and gain on one cursor.
2. **Burst replay.** Load the reconstructed original and the 121,997× case. Jump to peak separation, first clip, first phase reversal and first equality. Preserve zero values on a log plot with an explicit marker.
3. **Gain map.** Refine a selected band, preserve full grid coordinates, and show all intervals above a chosen threshold. Distinguish a missing crossing from zero gain.
4. **Continuous flow.** Show level curves, clock stalls, the conserved quantity and a numerical error check. Transfer local center and saddle multipliers to Reciprocal Locks.

I would keep these as independent experiments. The earlier [recursive velocity paper](../009_Recursive_Velocity/Recursive_Velocity_Def.pdf) motivates observing a phase increment. Here its sign is informative, so I would keep the signed increment beside its magnitude. The discrete burst peaks before the first reversal.

## Data and reproduction

- [First 121 states](burst.csv) · [Perturbation checks](sensitivity.csv) · [576 reconstructed cells](gain_grid.csv) · [8,856 refined cells](refined_scan.csv)
- [First crossings](boundaries.csv) · [80-digit checks](precision.csv) · [Continuous and modal controls](modal_controls.csv)
- [Discrete replay](replay.py) · [Precision check](precision.py) · [Smooth equations and lab comparison](continuous.py) · [Figures](figures.py)

From this folder in Command Prompt, use the following commands. The continuous check imports the existing web math module through Node without starting or editing the application. A value of −1 in a scan event column means no such event was recorded before the pair became identical or the horizon ended. Identical offset states stay identical. Blank first crossings indicate unmet thresholds.

    conda activate torment
    python -B replay.py
    python -B precision.py
    python -B continuous.py
    python -B figures.py
