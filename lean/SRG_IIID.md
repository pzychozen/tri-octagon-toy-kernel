# Moving weights and arithmetic correlations

[Article](../notebook/SRG_33/addendum_D/addendum_D.pdf) · [Replay](../notebook/SRG_33/addendum_D/README.md) · [Finite argument](../notebook/SRG_33/addendum_D/FINITE_WINDOW.md) · [Earlier arithmetic setup](SRG_IIIB.md)

Six modules add **67 named public results**. The original 24 standalone Lean statements were checked separately on Lean 4.37.0-rc2. They are integrated in Moving, Shared and Compression. Their namespaces and public imports follow the TriOctagon project. The project total counts each integrated statement once.

| Module | Count | Checked implications |
|---|---:|---|
| [SRGDMoving](TriOctagon/SRGDMoving.lean) | 13 | Fifth-difference coefficients, energy aggregation, impossibility and speed bounds. energy_caps and energy_share use tight rational input intervals. |
| [SRGDShared](TriOctagon/SRGDShared.lean) | 10 | The two-path product rule through order six, signed bounds, distortion under changing synchronous similarities. |
| [SRGDCompression](TriOctagon/SRGDCompression.lean) | 11 | The abstract shift and self-adjointness assumptions give the finite moment prefix. raw_first_error includes the leading Chebyshev factor. deficit checks the sign under strict positivity. |
| [SRGDHilbert](TriOctagon/SRGDHilbert.lean) | 16 | Difference norms in a real inner product space, Cauchy bounds for seven readings, and the triangle estimate for a slowly moving isometry. moving_speed gives the strict lower limit 0.00002168 from a line certificate. |
| [SRGDTrace](TriOctagon/SRGDTrace.lean) | 5 | A trace inequality for any finite number of synchronous pairs. six_readings excludes the specified pair of Gram realizations if the two supplied squared bounds straddle 64. |
| [SRGDWindow](TriOctagon/SRGDWindow.lean) | 12 | Finite geometric multiplier, damping and lag-error budget. fixed_tail gives an overshoot above 0.0000046 by lag 59,999 from the two window bounds and a positive remainder. incompatible_prefix rules out exact agreement through lag 2N−1 at N ≥ 30,000 under those bounds. |

## Where the inputs come from

* [check_enclosed.py](../notebook/SRG_33/addendum_D/check_enclosed.py) compares the six scaled input intervals in SRGDMoving.Enclosed directly to the Addendum A certificate. The certified state-line lower bound, the particular measured similarities and the feasibility checks for the shorter prefixes are external. [The prefix argument](../notebook/SRG_33/addendum_D/PREFIXES.md) distinguishes these checks from the Lean inequality.
* The compression module does not assume an infinite array of positive arithmetic moments. Matrix construction, the identification of the residual as a Schur pivot and the directed numerical sign checks are provided by the paper and the replay. The statement about the first error is conditional on those inputs.
* The window uses raw correlations. Its analytic lower and upper bounds use rational block estimates, the paired product for the completed function and a published finite-height verification. Lean checks the indicated implications. It does not formalize the Hadamard expansion, the height verification or the [asymptotic analysis](../notebook/SRG_33/addendum_D/analytic_review.md). The GPU search supplies no formal premises.

Run the [repository verifier](README.md) to rebuild, audit exported declarations and check the [index](THEOREMS.md).
