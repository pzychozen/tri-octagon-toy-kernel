# 028 · Forward–backward recursion and the color plots

24 December 2026 · [Notebook](../START_HERE.md) · [Previous color discussion](../027_Color_and_Optical_Selection/README.md)

**The author's question.** Can the S in the two recursion papers recover the horizontal coordinate s from the color plots?

| Symbol | Meaning in its own source |
| --- | --- |
| S₁, S₂, S₃ | The three octagonal layers. The cyclic shift takes S₁ → S₂ → S₃ → S₁. [Main paper, pp. 6 and 10, Eqs. 8–9 and 24–26](Forward_Backward_recursion-1.pdf#page=10) |
| S in the basis (vis, L, S) | Short-path return through local folding. The basis label identifies a channel. Its amplitude is ψ_S, its normalized weight is \|ψ_S\|², and β_S controls transfer into it. [Main paper, §17](Forward_Backward_recursion-1.pdf#page=32) · [Patch, §§2–3](patch_one_Forward_Backward_recursion-1.pdf#page=3) |
| s on the [ring plot](../027_Color_and_Optical_Selection/annot_sectors_967ebd6f.png) | A scan coordinate reaching 3.5. The channel weight and the patch's β_S are bounded by 1. Neither paper specifies a mapping to this axis. Its definition remains open. The original plotting command, sweep table or caption would resolve it. |

## The channel operator carried into the lab

[Patch, §2](patch_one_Forward_Backward_recursion-1.pdf#page=3) uses T_chan = D R₋ U₊ with D = diag(d_vis, 1, 1). The [v4.0 RSB engine](../TriOcta_Lab/v40/rsb_model.py) builds the same matrix and applies it to each phase and helicity pair before its additional operations. The patch's [phase diagram](patch_one_Forward_Backward_recursion-1.pdf#page=5) sweeps α_L and d_vis. The shell shift in the main paper and the channel matrix in the patch act on different coordinates.

## A link to the optical thought experiment in 027

**Conditional calculation.** In [Eq. 26](Forward_Backward_recursion-1.pdf#page=10), take one complete three-layer cycle, N_cyc = 3. Isolate the sum between the entry map and damping. Divide by three for comparison. With T̂ the cyclic shift, the resulting average acts as

    P = (I + T̂ + T̂²)/3
    P(a,b,c) = (a+b+c)(1,1,1)/3.

For three unit phasors x, the fraction of squared norm retained is

    ‖Px‖² / ‖x‖² = |exp(iφ₁) + exp(iφ₂) + exp(iφ₃)|² / 9.

This equals the normalized intensity in the equal-path, equal-weight example from 027. Aligned phases pass intact. Phases 0°, 120°, 240° cancel. Both score 1 under the [third-harmonic coherence](../TriOcta_Lab/v40/phase_triad_sync.py).

The agreement is exact under the stated assumptions. The paper leaves the cycle count symbolic. The calculation does not identify the optical field with the shell state, equate the plotted coherence to a kernel diagnostic or assign the smaller displayed Tri-Octagon to the short-path channel. No application change was made.
