# Where the two sample lists agree

[HISTORY §5](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/KERNEL_HISTORY_AND_COMPARISON/source/KERNEL_HISTORY_AND_COMPARISON_v0.1.md) · [AX02 implementation](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/axial_observables.py)

## Two recorders

[HistoryRows](TriOctagon/HistoryRows.lean) compares the historical pre-update rows and separate terminal with a direct sampler of the current recurrence at the matched settings. The two recorders use the same initial triad and tick function. The old recorder advances the triad, sector and observer time, consumes the newly committed triad once for the EMA mode, and writes the observations. The new sampler indexes the native iterates and evaluates the history formula on samples 1 through \(n\).

* `with_terminal` proves list equality for every number of updates in either staged or EMA mode, including zero updates. It uses the constructor-zero cache policy.
* `initial_only` and `refresh_iff` isolate the difference made by refreshing the first observation. Equality of the whole lists then requires the initial detached observation to vanish. Nonzero initial chirality suffices to distinguish them.
* Sector arithmetic is modulo 12. Both observers use repeated application of a common time increment function. This preserves the distinction between incrementing a clock and multiplying a tick count by a decimal constant.

The observer formulas use the historical decimal parameters as exact rationals. This is a result about the mathematical comparison. The independent software provenance, floating-point exceptional cases and production services stay outside the theorem.

## Detached axial diagnostics

[AxialChecks](TriOctagon/AxialChecks.lean) checks all seven exact snapshot residuals. It proves the skew reconstruction, annihilation of the chiral vector by the real Gram matrix, recovery from the two axial components and total, zero vertical component, sum of principal minors, bilinear identity and squared-norm decomposition. The formulas also hold at zero.

The independent congruence check applies \(I+\varepsilon D+gL\) on both sides of the area matrix. Its result agrees with the five amplitude terms plus the initial matrix. Pairwise phase rotation gives the same prediction as the full seven-term ledger. The [supplied-pair contract](TriOctagon/PassiveContract.lean) still distinguishes a correct index from evidence of ancestry. Even a zero comparison residual can occur for an unrelated sample.

[AtlasReview](TriOctagon/AtlasReview.lean) reconciles the 75 crosswalk keys with the 67 preserved and eight reassessed rows. Its 347 evidence references resolve against the transcribed registry. All 138 recorded checks passed, including one for each row. The two Windows runtime caveats remain open. The optional [record comparison](EVIDENCE.md) covers source provenance separately.
