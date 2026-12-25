# Recursive time

[Lab](README.md) · [Research notebook 035](../035_Time_Induced_Symmetry/README.md) · [Derivations](../035_Time_Induced_Symmetry/checks.md) · [Checks](VALIDATION.md#recursive-time)

Open **Recursive time** from the top navigation or append `#time` to the local lab address. The workspace runs in your browser. Two initial states in this experiment have their own local variables. The nested TriOctagons in the Observatory still show one shared TORMENT state. No lab recording is required. Use **Export CSV** before reloading to keep results.

Use **Settling order** to open the [recorded observations](ORDERING.md). That comparison reads Tri-Octagon histories independently of the clock experiment. The return link keeps your clock settings.

## A first replay

![The reconstructed burst beside three clock controls](TimePair.png)

1. Start with **Paired clocks → Original grid · 24 rows**. The cursor starts at the largest separation, step 72. The hands show phase modulo 2π. Each outer arc shows its own ρ. The dashed hand follows a third trajectory that started at ρ*.
2. Enable **Keep step when switching** and choose **Shared replay**. Both perturbed states now receive the unperturbed clock sequence. The values on the rule buttons are whole-run peaks. The right panel follows the cursor.
3. Return to **Own offset** and choose **Burst replay**. Jump to **Largest |Δφ|** at 71, **Peak gain** at 72, **First reversal** at 89 and **First clip** at 102. In this case the first backward reference tick follows the burst. After equality, the gain sits on a separate zero line.
4. Select **369 rows · before clip**. The state separation grows from 0.000002 to about 0.243994 at step 449. The first lower clip comes at 536. Compare **1,473 rows · after clip** where the peak follows the clip by eight updates.

![The 369-row preset at maximum separation](TimeFine.png)

Click or drag a time plot to scrub through the visible interval. The slider covers the full run. **Full run** and **Peak window** switch the graph scale. Playback starts at the current sample. The leftmost playback button returns to the start. Switching workspaces pauses playback.

## What advances the clock

For ρ±(0) = ρ* ± δ, define W(ρ) = κ tan(ρ − ρ*) and S(φ) = sin(E₀ + A sin φ). All angles use radians. The discrete update clips ρ + ν(1 − ρ)S(φ) into [0, 1]. The tan cap of 20 never binds on this domain.

| Rule | Phase applied at update t | Reference peak gain |
| --- | --- | ---: |
| External | ωt | 1.000× |
| Shared replay | ωt + W(ρ₀(t)) for both, starting ρ₀ at ρ* | 2.613× |
| Own offset | ωt + W(ρ±(t)) for each state | 1,211.778× |
| Accumulated | Add ω + W(ρ±(t)) to each previous phase, starting at zero | 1.579× |
| Accumulated with individual starts | Same update with φ±(0) = W(ρ±(0)) | 2.128× |

The first paper's offset scan and the later accumulated rule answer different questions. Accumulation uses simultaneous unit steps. The initial offsets are an optional control. Signed Δφ is the unwrapped difference φ+ − φ−. The reference tick measures φ₀(t+1) − φ₀(t). The gain G(t) is |ρ+ − ρ−|/(2δ), starting at 1. Recovery is the first G ≤ 1 after a peak above 1. Exact ρ equality can be temporary under accumulated phases.

The **clock CSV** includes all four gains and the selected rule's states, phases, tick and clip mask. The mask is 1 for the minus state, 2 for the plus state and 3 for both. The final tick is blank. The log plot groups positive gains ≤ 0.01 at its lowest positive tick. Export retains raw values.

## Sampling the band

![Gain atlas and a vertical section of the band](TimeAtlas.png)

The original grid and E₀ = 0.24476 are inferred from the supplied figures. **Rounded caption** gives about 60.63×. Choose **Replay cell** for full precision. The grid uses 24 geometric frequencies from 0.03 to 0.2 and linear κ from 1.5 to 6. The default inputs are ρ* = 0.618, δ = 10⁻⁶, ν = 0.08, A = 1 and 12,000 updates. Edit these in **Paired clocks**. The atlas always uses the individual offset rule.

| κ samples | Best sampled row, column starting at 0 | Gain | Peak step | First clip | First equality |
| ---: | --- | ---: | ---: | ---: | ---: |
| 24 | 17, 18 | 1,211.78× | 72 | 102 | 102 |
| 93 | 47, 18 | 9,618.46× | 439 | 440 | 441 |
| 369 | 89, 5 | 121,997.20× | 449 | 536 | 537 |
| 1,473 | 515, 13 | 135,263.50× | 457 | 449 | 499 |

**Scan grid** applies edited bounds or resolution in a background worker. **Refine around cell** scans up to two neighboring intervals on either side in both directions. **Original bounds** restores the 24 × 24 grid. Color scales logarithmically to the current scan maximum. Narrow pixel rows display the largest gain in their group. Click the map, then use arrow keys or the lower plot to inspect exact samples.

The white line connects the lowest sampled κ meeting the chosen threshold at each ω. Gaps indicate no crossing. The right panel lists all qualifying sampled intervals. An isolated row can be the only hit. These are finite-time measurements on a grid. A higher sampled peak need not be the largest possible gain.

The **atlas CSV** includes coordinates, scan settings, zero-based indices, interval starts, first crossings and event times. Cells stop at exact equality in browser arithmetic or the horizon. The offset states remain together after equality. A blank clip means there was none through the exported `observed_through` step. Full replay can show a later common clip. Equality near machine precision can shift between math libraries.

## Smooth interior and Reciprocal Locks

![A near-center trajectory, the zero-speed line and the saddle level](TimeFlow.png)

The second paper uses a phase velocity Ω(ρ) = ω + κ tanh[α(ρ − ρ*)]/tanh α. The equations are ρ̇ = ν(1 − ρ)S(φ) and φ̇ = Ω(ρ). **Use paired parameters** copies the drive and split once. Smooth paths use RK4 with step 0.005 and samples every 0.1 through t = 120. Paths stop at interior exit. The plot follows the unwrapped phase one turn at a time.

The teal path follows a level of H = ∫ from ρ* to ρ of Ω(s)/(1 − s) ds − ν ∫ from 0 to φ of S(v) dv. The two derivatives along the flow cancel. Independent quadrature evaluates H at every plotted sample. Choose **H − H₀** to see numerical drift. The **interior CSV** includes H, the signed drift, phase velocity, sampled gain, local B values and settings. A missing gain indicates that a perturbed path has left the interior.

The violet line marks Ω = 0. The center and saddle on this line have different phases. The amber dashed contour is the saddle level. For a local rate magnitude σ and sampling interval h, the half trace q equals cos(hσ) at the center and cosh(hσ) at the saddle. Changing h only affects the sampled linear comparison.

**Center → Locks** and **Saddle → Locks** open [Reciprocal locks](FLOW_LAB.md#reciprocal-locks) under the scan convention at A = π, δ = 0 and B = (π + 1)q. The reference B values are approximately 3.52249033 and 4.79316775. The mapping matches the sampled linear multipliers. It makes no identification of nonlinear dynamics. Transfer is unavailable at a degeneracy, if there is no distinct interior equilibrium pair, or if |B| exceeds 11 in the receiving workspace.
