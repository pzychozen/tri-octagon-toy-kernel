# Settling order

[Lab](README.md) · [Notebook 036](../036_Temporal_Ordering/README.md) · [Source definitions](../036_Temporal_Ordering/checks.md) · [Verification](VALIDATION.md#settling-order)

Open **Observations → Settling order** or follow **Settling order** from **Recursive time**. A direct link uses `#ordering` on the running lab address. **Methods** opens the definitions in the application.

## Try the reversal

Choose **200-sample reversal** in the left panel. The example opens seed 3 at g = 0.10, ε = 0.02 and k₃ scale 0.8 with the cursor at t = 7.75. The comparison below the plot includes the same 24 recordings at that coupling. Press **Switch to 30 / 7 / 60** and back. Only the variance window, hold and tail change.

| Window / hold / tail | Seed 3 J | Seed 3 total Z | J first | Tie | Z first |
| --- | ---: | ---: | ---: | ---: | ---: |
| 20 / 5 / 50 | 8.15 | 7.75 | 1 | 1 | 22 |
| 30 / 7 / 60 | 0 | 7.80 | 24 | 0 | 0 |

A reported time of zero means the initial window qualified under a threshold learned from later samples. This example shows why a change of order alone cannot establish that the underlying trajectory changed. [Matched seed results](../036_Temporal_Ordering/split200_pairs.csv)

![Changing the detector settings on 24 fixed recordings](OrderCompare.png)

## Components

All four lanes share one time cursor and use independent vertical scales. **Reset** restores the first 300 samples of control seed 1. At the default settings the weighted chiral norm settles at 4.15, J at 11.65 and both the macro and total norms at 12.8. The total comes from the vector sum before taking its norm. A small chiral contribution can settle well before the blend.

![Four observations on one history](OrderComponents.png)

- Click a lane to inspect its signal or variance. Select an event under **Inspect event** to jump to its estimated time. Use **Confirm** to reach the last sample needed to establish that estimate. Circles mark estimates and diamonds mark confirmations.
- **Notebook 036 · controls** provides 72 local replays with 600 samples each at Δt = 0.05 and ε = 0.02. There are three couplings, three k₃ scales and eight seeds. **At this g** groups 24 controls. **All 72** expands the comparison. These trajectories were generated for the notebook. The exact inputs of the paper’s Figure 1 remain unidentified.
- **Current Observatory run** reads the finite prefix of the saved shared state, including its actual time array, weights and initial buffers. Use the Run library to change recordings. The two displayed shells still share one state. The controls and atlas also work without an Observatory run.
- **Export trace** includes samples, both quadratures, selected variances, cutoffs and settings. **Detector summary** includes all four rules and all four channels. **Download comparison** uses the current group of controls. Blank times denote absent events. Sample indices start at zero.

## Quarter-turn

Drag the hand, use the angle slider or select **+90°**. The dashed hand is the original direction of P and the solid hand is the turned direction. The dial uses a unit radius for nonzero P. The readouts and lower graph retain the original amplitudes.

For P = Ω₁ conjugate(Ω₂) Ω₃ the turned reading is Jψ = cos(ψ) Im(P) + sin(ψ) Re(P). At +90° it is exactly Re(P). A common turn preserves the pair areas. The stored chiral, macro and total readings are ‖β C‖, ‖α M‖ and ‖α M + β C‖. The readout leaves the recorded observer schedule and model state untouched.

![Turning the J projection while viewing the recorded chiral norm](OrderTurn.png)

At 300 samples historical v5 gives a different J settling step for 69 of 72 controls after a quarter-turn. For g = 0.20, k₃ scale 1.2 and seed 8, J moves from 12.7 to 7.8 and total Z stays at 12.8. [Paired readings](../036_Temporal_Ordering/local_pairs.csv)

## Detectors

Pick a row in **Detectors**. Negative Δ = tJ − tZ means J first. A positive value means total Z first. A tie requires two defined times. The lower plot displays log₁₀(variance / threshold), clipped to [−6, 12] for display. The dashed zero line is the cutoff. Calculations and exports use the unclipped values.

| Rule | First qualifying index | Confirmation |
| --- | --- | --- |
| Historical v5 | Centered, zero-padded variance max(0, E[X²] − E[X]²). Both the current variance and the mean over h variance samples starting there must be ≤ 2 × median of the last L variances + 10⁻²⁰. The historical loop omits the last possible start. | Final sample |
| Two-pass | Same rule with variance computed from squared deviations about each window mean to test numerical cancellation | Final sample |
| Finite hold | Full trailing population variance below δ for h consecutive endpoints, including the first. This is m + 1 tests in Eq. 8. | Estimate + h − 1 |
| Through end | Full trailing population variance below δ for every endpoint from the estimate to the end | Final sample |

**Horizon** and **Samples** truncate the same recording. For N samples the automatic settings are w = min(N, max(20, round(0.10 N))), h = max(5, floor(w / 4)) and L = min(N, max(50, round(0.20 N))). Pin sizes to keep them fixed. The two paper rules share the editable absolute threshold δ, initially 10⁻⁸. Only the relative rules use L. Through end ignores h.

**Short** means there were too few samples for the chosen settings. **Unsettled** means no qualifying event appeared in the selected prefix. **Overflow** flags nonfinite variance arithmetic. Missing estimates are excluded from paired statistics.

## Ordering atlas

![The historical grid and individual seed times](OrderAtlas.png)

Choose a coupling slice, then click a cell or use the arrow keys with the grid focused. The lower plot shows the 32 seeds in that cell. Select a seed to inspect its recorded times or first bad step. **Most Z-first cases**, **Missing times** and **Mixed finiteness** jump to examples. Hatched cells have no eligible pairs when plotting a fraction or mean. Count maps retain zero counts.

The [January archive](../036_Temporal_Ordering/README.md) contains 34,848 historical Tri-Octagon seed summaries from Figure 2. There are 27,876 finite pairs with both times. They include 27,660 J-first outcomes, 135 ties and 81 Z-first outcomes. Another 20 finite runs lack a time and 6,952 are nonfinite. Eleven of the nonfinite runs contain both time fields and remain excluded. The two-sided 95% Clopper–Pearson intervals describe the Z-first fraction within an eligible cell. The same seeds recur across cells.

**Export all cells** and **All seed rows** include the archive identifier. The archive stores summary times, so the live angle and detector controls apply only to recordings. RGD supplies a timing question here. These tools do not simulate a separate RGD operator or introduce any feedback into TORMENT.
