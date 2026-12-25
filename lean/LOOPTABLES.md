# GM06 C23 · Saved finite-radius controls

[The claim crosswalk](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/CLAIM_SOURCE_CROSSWALK.md#L29) identifies two tables. [LoopTables.lean](TriOctagon/LoopTables.lean) compares the decimal literals as exact rationals.

| Location | Rows | Fields in [the saved record](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/evidence/GM06/CHECK_RESULTS.json#L372) |
| --- | --- | --- |
| [Coaxial table](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/02_field.tex#L66) | \(z/w=2,4,8\) | `contour`, `center_curl_component`, `center_error_bound` |
| [Three-source table](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/04_receiver.tex#L83) | \(R/w=100,200\) | `contour_by_N["256"]`, `leading_component`, `absolute_error_bound` |

`LoopTables.all_fifteen` proves that rounding each saved value to the corresponding printed place gives the manuscript value. The error is strictly below half a unit of that place in all 15 cells. `reported_bounds` checks the listed difference bounds for both the saved and the printed decimals.

`coax_agreement` and `native_agreement` compare the other stored estimates using [the original arithmetic tolerances](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/evidence/GM06/checks.py#L147). The first comparison uses absolute error below \(2\times10^{-13}\). The second uses \(10^{-8}\) times the absolute leading component. This distinction matters because the 64- and 128-point contours can pass the tolerance while differing from the 256-point entry at the last printed place.

The source and manuscript literals were checked against their transcriptions separately. Lean proves statements about the transcribed rationals. The checks use [saved observations only](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/CLAIM_SOURCE_CROSSWALK.md#L56). They do not rerun quadrature, certify integration accuracy, or establish the continuum formulas.
