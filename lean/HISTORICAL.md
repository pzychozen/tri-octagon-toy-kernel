# Matched historical recurrence

[HISTORY-01, §§3–4](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/KERNEL_HISTORY_AND_COMPARISON/source/KERNEL_HISTORY_AND_COMPARISON_v0.1.md#L50) · [Historical.lean](TriOctagon/Historical.lean)

Run `lake build TriOctagon.Historical`. The theorem concerns the ideal arithmetic of the ordered three-site recurrence. All coefficients are fixed. Both sides use the same initial complex triad, one simultaneous prestage, neighbor minus own phase and zero angle at exact zero.

- `Historical.L_action` proves that the historical matrix with diagonal −2 and off-diagonal +1 gives the native cyclic Laplacian. `others` identifies the sum over both other indices with the two ring neighbors.
- `matched` identifies the polar formula at \(\epsilon=1/20\), \(g=1/5\), \(\lambda=1/1000\) with the native map for any matched wells. `trajectories` specializes the equality to the historical scaled, soft and simple decimal profiles and every nonnegative iterate. The optional offset and sample are both zero.
- `changed_profile` separates historical simple from current L01 on the all-ones input. `zero_angle` uses the prestage \((0,i,i)\). Changing the phase convention at the zero neighbor from 0 to π reverses the nonzero site's increment and changes its result.

The latter is an exact comparison between angle conventions. Lean does not model signed binary64 zeros, archived helper code, initialization choices, observer configuration, provenance or production equivalence. Those parts of HISTORY-01 remain documentary or executable checks.
