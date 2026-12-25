# Seven claims that began with no assigned proof

These checks use [the physics tree at 83a7c0f5](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7). The [claim register](COVERAGE.md) assigns partial credit to bounded mathematical results. File checks have a separate role.

## Three different operator settings

[OperatorHistory](TriOctagon/OperatorHistory.lean) checks specific deductions from [SRG Origins §§7–8](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_ORIGINS_FROM_GEOMETRY_TO_RECURSION/publication/v0.1.1/manuscript/SRG_ORIGINS_v0.1.1.tex#L887), SRG-ORIG-01.

* The sampled TGMO points lie on the stated minor circle in the plane x = y. The fixed-neighbor and rebuilt-neighbor position rule uses the current neighbor mean. For one coordinate and the same starting position, the outputs before subsequent processing agree exactly when the means agree. A mean difference of d changes the output by at least 0.05 |d|. Different neighbor lists can still have identical means.
* January's worked 3 × 3 example uses unit spacing in both directions, step 0.1, limit 9 and offset 10⁻⁹. The proof evaluates the stencil on every cell. The nonlinear term reads the incoming field. Both compressors agree on the center and four edge entries. On the four zero corners the paper compressor returns 1 and the signed one returns 0.
* In March's Infinity update, exchanging the two sectors before the simultaneous update commutes with swapping its output precisely when each coordinate already equals its own neighbor mean. This holds for every common cross coefficient, including the assigned sinusoid. The statement concerns rows with neighbors before later gains.

[TowerRow](TriOctagon/TowerRow.lean) checks (28) and (29) in §8.3. An empty neighbor set or weight sum below 10⁻¹⁰ skips the entire mix. On an active row, moving the additive matches inside the sine multiplier gives the same result exactly when the sine or the total addition vanishes. At phase zero, a positive constant row strictly grows under positive total additions and normalized neighbor weights. These statements stop before H, fusion and compression.

With Ω = 0.244, the static zeta argument exceeds one for positive ω exactly when ω > Ω/φ. The boundary gives one. At ω = Ωφⁿ for natural n, the argument is 2n + 3 and the older odd index must be m = n + 1. These bands pass the diagnostic cutoff of 1.01. This is an index calculation with no time recursion or measured coupling.

These differences do not establish historical chronology. [ORIG-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GEOMETRIC_ORIGINS_AND_NORMALIZATION/publication/v0.2/history.tex#L2) explicitly concerns a retrospective account. The neighboring [geometry proofs](TriOctagon/Origins.lean) cannot establish the author's motivation.

## Counting the frozen atlas

[AtlasReview](TriOctagon/AtlasReview.lean) checks the revalidation and receipt. The optional [source checker](check_records.py) also compares the ordered registry, changes, every evidence list, all receipt items and the three caveat records with the pinned JSON. See [the scope of the record proofs](HISTORY_ROWS.md).

[AtlasCensus](TriOctagon/AtlasCensus.lean) checks the finite table for [ATLAS-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/completeness/v0.2/TRIOCTAGON_CURRENT_KERNEL_MATHEMATICAL_COMPLETENESS_REVIEW_v0.2.md#L139). The declared ranges agree in order with all 75 keys and none occurs twice. There are 24 core, 27 optional, 8 historical, 13 research-only and 3 open entries. The depth counts are 47 full, 11 sufficient and 17 inapplicable. Eight software, six historical literal and three deliberately open rows account exactly for those 17. The three open keys are O01, O02 and O03.

The optional checker compares these inputs with the [K0 ledger](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/K0_KERNEL_DEFINITION_LEDGER_v0.1.md) and [v0.2 crosswalk](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/completeness/v0.2/TRIOCTAGON_CURRENT_KERNEL_ATLAS_CROSSWALK_v0.2.json). It verifies the 67 preserved and eight reassessed entries, and reads all 138 recorded passes. Entries 07 and 08 retain their Windows stderr caveats. The check does not rerun the historical software or adjudicate the reviewer's coverage judgments.

## Records and open questions

* [VOL-III-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_BAND_AND_LOCAL_FUSION_SIM06_SIM07/publication/v0.1-R1/closing_sections.tex#L68) closes two finite reconstruction scopes. The checker verifies lengths and SHA-256 for 38 S6, 45 S7C and 75 S7R copies. The original individual paths and runtime environments remain unavailable. R3 retains review status and the field-merger study remains deferred.
* [GM06:C24](GM06_RECORDS.md) is a navigation and provenance claim. Its separate checker follows the science edition's manifest, primary locators and claim links.
* [GM01:OPEN-01 and GM02:GM02-O1](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/06_observation.tex#L1) ask about physical selection, calibration, storage, clock, field propagation and motion. See the [one-step mass test](MASSTEST.md) and the [record ambiguity](BINDINGS.md). The [two-trial inverse calculation](CALIBRATION.md) identifies what an additional independent work measurement could settle. An independently calibrated physical source and store remain open.

## Reproduction

From this directory with an unmodified local physics checkout, run the following optional checks. The checker reads the pinned files and never runs programs from that tree.

```bat
conda activate torment
python -B check_records.py "PATH_TO_PINNED_TREE"
python -B check_gm06.py "PATH_TO_PINNED_TREE"
```

[check_records.py](check_records.py) checks ten Git blob identities and the scope markers. It compares the 12,830 integers in the [ABC interval records](ABCGRAPH.md) against exact fractions and uses the saved manifests for evidence comparisons. It permits CRLF to LF conversion only when the resulting bytes match the expected digest. File identity cannot authenticate a historical narrative. Neither script is required by Lean.
