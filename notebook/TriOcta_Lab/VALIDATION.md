# TriOcta Lab verification

Local build and checks on 24 December 2026. Runs used Command Prompt with `conda activate torment` on the author's Windows machine. The environment had Python 3.11.15, NumPy 2.4.4, SciPy 1.17.1, SymPy 1.14.0, Matplotlib 3.10.9 and pandas 3.0.3. The application uses the existing environment and works offline.

## Math atlas · 25 December 2026

The [verification commands](ATLAS.md#verification) cover 14 instruments, 62 presets, 277 configurations and 31 citations. The new geometry checks include 70 independent interior sections, both signed face lists, the seven reference sphere presets, the projected cube tie, the nonzero height gaps and the oriented area signs. The clock checks compare angular quadrature at two resolutions with an independent Bessel series. The branch solver passed all 5,001 selectable offsets. The accepted R2 installation passed its own integrity verification.

The headless Firefox test exercised all presets, sweep, source filters, revision links, responsive layout, CSV and JSON payloads. The existing active readouts and 11 saved runs were unchanged. The original cube checks passed against the running mesh. [Detailed checks and limitations](../045_Science_Atlas/README.md)

## Portal gate and memory

The [panel extension](../042_Portal_Geometry/gated_pair/panels/README.md) was checked with the live 043 mesh, all 48 combinations of counters, delays and routes, both test cohorts and an independent 55-digit replay of eight pairs. The original optics and SRG detector were evaluated on 15,360 captured states. The bridge browser check now includes the seventh instrument, direct link, phase interventions, original two-link comparison, noise sweep and responsive layouts.

[Guide and regeneration commands](PORTAL_GATE.md#reproduction) · [Numerical checks](tests/portal_gate_checks.mjs) · [Frozen rule tests](tests/portal_gate_holdout.mjs)

On port 49739 the numerical checks verified the original one-way readouts, complete removal of the sender, clamped states, identical applied terms, face coordinates on both cubes at 721 angles, all 34 two-receiver cases and eight return protocols. The original angular step yields seven writes, 113 closed ticks and seven returns. The 128 constant-speed conditions include half-step misses. The independent repeat records 191 comparisons using saved rules. Rebuilding the three observer JSON files produced identical SHA-256 hashes.

The Firefox bridge checks exercised the six instruments, controls, export, navigation, unchanged live readout and run count, plus desktop and phone layouts at 1,440, 1,150 and 390 pixels. Existing portal, carrier, harmonic and cube numerical suites passed. Read the [trial limitations](../042_Portal_Geometry/gated_pair/return/README.md) before interpreting a clean score.

## Inner gate and harmonics

[Guide](HARMONICS.md) · [Threshold derivation](../043_Monster_Cube/inner_gate/README.md) · [Numerical checks](tests/harmonics_checks.mjs) · [Browser harness](tests/browser.mjs)

From TriOcta_Lab in Command Prompt, use the port printed by the lab. The example below uses the port tested here. Omit the port from the numerical checks to use the saved 043 geometry.

~~~bat
conda activate torment
node tests\harmonics_checks.mjs 49739
node tests\cube_checks.mjs 49739
~~~

The [data builder](tests/build_harmonics.py) regenerates the packed archive from the 044 tables and the original ZIP. The [study generator](tests/gate_study.mjs) writes 1,440 arc rows, intervals at seven scales, 20 sampling grids and 12 receiver batches beside the 043 addenda.

* The live mesh passed 6,480,504 arc–panel checks. Two full turns at 0.01° spacing cover 0.78 and 0.84. Five more at 0.1° cover the two original thresholds, 0.90, 0.97 and 0.99. Each sweep includes both endpoints. At each angle the direct count and maximum agreed with the analytic supports on every panel. Among 156,198 points the smallest finite-side margin was 0.3044459 outer widths and the maximum plane residual was below 1.67 × 10⁻¹⁶ widths.
* Separate assertions check the triple threshold, the six roots at 0.99, the labels around 30°, all three size allocations, analytic angle and time coverage, offsets, direction reversal, binary Fourier coefficients and spatial symmetries. The original cube suite also passed its 259,272 contact tests.
* Checks cover rotation compensation, the radial control, absent box values, the paired complex amplitudes at height 1 and all 8,000 historical zero-coupling lock counts. The receiver controls check matching open time, a closed gate, an always-open gate and an intentionally mistimed input.
* Firefox passed the cube and harmonics tests with separate temporary profiles. The latter checked all six views, JSON payloads, exact scale round trips, common rotation, relative playback, recorded readouts and saved run count, and widths of 1,440, 1,150 and 390 pixels. For a fresh empty Firefox profile directory use `node tests\browser.mjs "path-to-profile" 49739 harmonics`. Repeat with a different empty profile and `cube` for the original views.

## Cube geometry

Run `node tests/cube_checks.mjs` after activating torment in Command Prompt. Add the local port as an argument to check the live app mesh. Both the notebook and live mesh passed. On port 49739 the largest difference from the notebook coordinates was 5.56 × 10⁻¹⁷ or less.

The [checks](tests/cube_checks.mjs) covered 3,601 angles from 0° to 360°, four inner scales, three size allocations, two layers and three finite panels, for 259,272 panel tests. The maximum absolute contact residual was below 2.23 × 10⁻¹⁶. All measured side margins were positive. The [geometry notes](CUBE.md) give the continuous-angle argument. Independent tests check arc endpoints, circle projections, arc crossings, the two word sets, graph transformations and the zero-exterior examples.

Firefox checked the workspace at 1440, 1150 and 390 pixels. The tests exercised the two presets, all four instruments, the co-rotation control, scale transfer, JSON exports, direct links, unchanged run count and unchanged Observatory readings. Run `node tests/browser.mjs "path-to-empty-test-profile" 49739 cube` with the appropriate local port and a separate empty Firefox profile directory. The portal and carrier regression suites also passed.

## Portal geometry

For the two additional oscillator studies, run `node tests/carrier_checks.mjs` in Command Prompt after `conda activate torment`. The [checks](tests/carrier_checks.mjs) passed 839,232 numerical comparisons. The largest absolute error was below 1.50 × 10⁻¹⁵. Paired memory separation agreed with the independent post-cut replay to within 7.32 × 10⁻¹⁶ in absolute units. The tests also check the individual peak ticks, strict sign and magnitude comparison, equal cut products, reversed ratio, controls, grid selection and export schemas.

Firefox verified both new views at 1440, 1150 and 390 pixels, carrier cell selection, threshold changes, both calculation methods, peak navigation, settings and CSV downloads, same-page links, unchanged run count and unchanged Observatory readings. The portals operate independently of the active run. [Peak audit and precision limits](../042_Portal_Geometry/channel_swap/README.md#does-the-swap-move-the-peak).

The [independent browser implementation](web/portal-math.js) is checked against the original Python model and [Research 042 measurements](../042_Portal_Geometry/checks.md). In Command Prompt after `conda activate torment`, run `node tests/portal_checks.mjs` from this directory. This uses the sibling notebook only for tests. No notebook files are needed to run the interface.

The [checks](tests/portal_checks.mjs) passed 327,945 numerical comparisons with a maximum absolute difference of 1.57 × 10⁻¹³ or less. Coverage includes the 6,000-step default, all 105 historical slots, sign reversal, six paths, reflection, free and replay protocols, all four snapshot ages, the 16 alignment cells, the reset trajectories and the four controls through lag 256. The browser and Python can round aligned errors differently close to zero.

Firefox in `portal` mode verified all four tools, both additional studies, methods, data and settings exports, map replay, 1440, 1150 and 390 pixel layouts, direct links and same-page link changes. The Observatory readouts and run count were unchanged. The Dual planes browser regression and numerical checks for Dual planes and Rhythm also passed.

## Dual planes

The [data builder](tests/build_planar_data.py) pins the SHA-256 of the supplied archive. It packs 2,400 checkpoint records without machine paths or empty mode fields. The app reads this local copy. Rebuilding it requires notebook 041. The original solver was unavailable.

In Command Prompt with `conda activate torment`, run `node tests/planar_checks.mjs` from the lab directory. The [checks](tests/planar_checks.mjs) compare each packed field with the original export and reproduce 24 cell summaries, the two event threshold tables, 40 time comparisons and 84 cross-coupling comparisons. They also check seed 5 as the only single replacement restoring all 100 ranks, seed 24’s energy change, invalid and flat observations, neutral growth, equilibrium and unattainable thresholds.

At 45° and α = 0.20, with shuffle seed 41, 1,000 browser-algorithm splits produced 79.198 of 80 mean peak matches, 1.010 with shuffled identities, and 1.184 energy matches. These reuse the same 100 samples. The notebook uses an independent NumPy shuffle.

The [Firefox checks](tests/browser.mjs) in `planar` mode exercised all panels, presets, archive navigation, the audit row, direct entry, CSV and settings export, and 1440, 1150 and 390 pixel widths. The Observatory readouts and run count were unchanged. The `rhythm` and `seeds` regression modes also passed.

## Rhythm

The [Rhythm checks](tests/rhythm_checks.mjs) use the original numerical tables from [040](../040_Reciprocal_Maps_and_Toroidal_Flow/README.md). Run `node tests/rhythm_checks.mjs 49739` from the lab directory in Command Prompt after `conda activate torment`, substituting the active local server port.

- The final 100 real and imaginary bearing comparisons for seed 24 matched the archived cosines, changes and medians to within 10⁻¹¹ for m = 1, 3, 6, 12. Tests also cover exact reversals, two-step returns, undefined directions, individual channels and recorded clock ticks.
- The map checks cover split, single and neutral basins, exact unity, reciprocal products, fixed points and convergence from both sides. Iteration at π and e recovered the larger attracting root to within 10⁻⁸ of 2.224315433.
- Phase integration reproduced all 540 classifications at time 20, with 539 still finite. Maximum absolute differences were below 2.53 × 10⁻⁹ for divergence time and 1.26 × 10⁻¹⁰ for the terminal time mean. The tests also compare unmodulated time with the analytic value, sum sector durations, check cutoff placement and full-circuit residuals, and exercise extreme controls. Agreement here concerns the scalar equation only.
- The [Firefox suite](tests/browser.mjs) in `rhythm` mode exercised the three instruments, linked panels, angle sources, presets, CSV and JSON exports, and direct entry. It checked widths 1440, 1150 and 390, original Observatory readouts and the saved run count. Browser modes `seeds`, `locks`, `time` and `sims` also passed. The [SIMS checks](tests/sims_checks.py) verified all 7,600 records and three full traces after exposing the existing recorded clock index in the replay response.

## SRG instruments

The [numerical checks](tests/seed_checks.py) load hash-pinned reference code from notebook 038 only during tests. Both January modes agree across 100 steps in mean, standard deviation and every retained field. The March triple matches all 300 incoming bounds and three group means exactly. The default Tower II run agrees over 600 passes within 9 × 10⁻¹⁶ absolute error for incoming mean, L, outgoing mean and four band means. Each November helicity row passes the complex H₃ rotation test.

Research 032 checks cover seed 24’s full recorded velocity and intensity history, its last hit, the exact half-turn intensity formula, the 400 historical one-step medians and the low-velocity subset. The [restart sweep](tests/axis_study.py) verifies each 100-update full replay against the recorded state sequence before saving the controls. Exchange checks include both ways to close the gate, a one-pass pulse, the two-way weight matrix, tracer consistency, placement counts and recovery scores.

Firefox checks in [seeds mode](tests/browser.mjs) exercise four instruments, the operator subview, exports, the January receiver, live phases, both TGMO signs, reference panels, fixed-bound controls and a fresh Half-turn link. They check horizontal overflow at 1150 and 390 pixels and compare the Observatory readouts and saved-run count before and after the visit. The existing three-body browser checks passed separately.

## Three-body probe

[Archive checks](tests/probe_checks.py) compared the packaged January pair with all 359,994 body rows, verified the link to the January Z signal and checked a saved Observatory trajectory before and after reading it. [Receiver checks](tests/probe_checks.mjs) compared all 1,141 eligible resets with the independent triangle tables, checked wall reflections in both directions, replayed the two histories and generated the [release results](data/retention.csv).

For an independent check, SciPy DOP853 integrated the softened three-body equations directly from the recorded gravity state after step 770. The first downward zero of −Re(H₃) − |Im(H₃)| ends class 2. With maximum step sizes 0.0005 and 0.0001, both estimates were 0.091523876 to nine decimal places. The maximum absolute sampled position coordinate stayed below 0.771 through time 0.10, well inside the wall at 1. The 16,384-substep Verlet comparison first sampled loss at 0.09152527. This check covers the first exit from the saved state. Later returns and the approach from step 399 can depend on integration resolution.

The [Firefox checks](tests/browser.mjs) covered the four observation views, the link to Settling order in both directions, fresh receiver runs, release from both starting conditions, CSV exports including the fine trace, the direct retention link and narrow layouts. Observatory readouts and the saved run count were unchanged. [Study guide](THREE_BODY.md)

## Settling order

[Numerical checks](tests/ordering_checks.py) matched the [notebook 036](../036_Temporal_Ordering/README.md) component steps for 72 controls, 360 pairs covering the four rules and the +90° readout, eight horizons with automatic and fixed sizes, and the 96 individual pairs across the four 200-sample settings. Additional checks cover missing events, insufficient windows, exact inequalities, finite-hold confirmation, variance overflow and invalid inputs.

The local [data builder](tests/build_ordering_data.py) verifies the SHA-256 of the original Figure 2 rows before packing them. The archive test counts outcomes directly from all 34,848 seed summaries and checks the paired means and exact Z-first intervals against the 1,089 cell records. Eleven nonfinite rows with both time fields are excluded. The controls are separate 600-sample replays generated using the notebook functions. Normal use reads the two packed files under [data/ordering](data/ordering/).

The live test checked the 5,000 samples in [the saved recording](runs/20261224-075609-de3726/) against direct complex rotation at 37° and the weighted component norms. Its history SHA-256 was unchanged. A separate temporary fixture stopped at the first nonfinite input.

Firefox passed the [ordering browser checks](tests/browser.mjs) from 340 to 1,440 pixels wide, including both directions of the detector reversal, all five CSV outputs, cursor jumps, playback, changing views, opening from Recursive time and returning to the same Observatory readouts and run count. A simulated empty library opened the controls without requesting a new run. The existing time and preview browser checks, [time math](tests/time_checks.mjs) and [optical and return checks](tests/observer_checks.py) also passed.

To repeat the checks from this folder in Command Prompt, start a lab with the example run on port 49739 and use a separate Firefox profile.

```bat
conda activate torment
python -B tests\ordering_checks.py
set "CHECK_PROFILE=%TEMP%\triocta-order-%RANDOM%-%RANDOM%"
mkdir "%CHECK_PROFILE%"
node tests\browser.mjs "%CHECK_PROFILE%" 49739 ordering
```

## Recursive time

[Numerical checks](tests/time_checks.mjs) compare the browser math module in Node against [notebook 035](../035_Time_Induced_Symmetry/README.md). All 121 reference samples were checked for both states, the reference, the four gains, the reference phase, signed phase gap and tick. All four preset winners agree with the 80-digit peak, clip and equality steps. Gain agreement was within 10⁻⁷ relative. The separate rounded caption control gives 60.634886×.

| Grid | Cells | Largest relative peak gain error | Different peak steps | Different first equalities | Different clip records |
| --- | ---: | ---: | ---: | ---: | ---: |
| 24 × 24 | 576 | 1.71 × 10⁻⁹ or less | 0 | 28 | 15 |
| 369 × 24 | 8,856 | 6.08 × 10⁻⁹ or less | 0 | 399 | 203 |

All first crossings for 10×, 30× and 100× agreed on both grids. The counts in the final two columns compare exact binary64 events across two math implementations. The atlas stops on floating-point equality, which can move across a later common clip. Its CSV records the observation horizon for every cell. Replay continues for the full run. Treat late equality and blank clip entries accordingly.

At the reference settings RK4 and separate quadrature gave maximum sampled |ΔH| below 2.4 × 10⁻¹⁴ near the center and 3.1 × 10⁻¹² for the running trajectory over 120 units. Both local lock B values and mode traces matched the notebook within 10⁻¹⁴ relative. Tests cover a missing stall, missing equilibria, unsupported transfer, exit from the smooth domain, and disjoint threshold intervals.

Firefox exercised all four resolutions up to 35,352 cells, refinement, cancellation, background scanning, event jumps, replay, exports, both transfers through Locks to Modes and layouts from 340 to 1,440 pixels. It checked the loaded Observatory readings and library count before and after. The existing Locks and Flow browser tests, lock controls and 1,220 stability checks passed.

Run in Command Prompt from the lab directory with the local lab running. Use its printed port and a separate Firefox profile directory.

```bat
conda activate torment
node tests/time_checks.mjs
node tests/browser.mjs "%TEMP%\triOcta-time-tests" 49739 time
```

## Reciprocal locks

24 December 2026. [Lock checks](tests/lock_checks.py) exercised both signs on 2,210 parameter combinations in the actual browser math module. An independent complex evaluation checked both levels of the original quotient, the slope magnitudes, quarter-turn, reciprocal radii and squared roots. There were 2,198 regular cases and 12 exclusions. Maximum angle error was below 1.34 × 10⁻¹⁵ rad. Maximum distance between squared locks and the linear eigenvalues was below 1.78 × 10⁻¹⁵.

The six pairs of saved control slopes matched the original positive-side log strings converted to binary64 in experiments 1 and 2. The maximum angle discrepancy relative to the stored coordinates was below 1.12 × 10⁻¹⁶ rad. The 101-position sweep is a fresh double-precision calculation, with three archived comparisons available per original path.

Firefox verified the direct link, both signs, archived controls, playback, chart changes, exclusions, crossing, fixed ratio, mode transfer, CSV and layout widths from 340 to 1,440 pixels. The loaded recording and library count stayed unchanged. The existing Flow, SIMS and preview browser checks and the optical and modal numerical tests passed.

Run from the lab folder in Command Prompt. Substitute the running port and an isolated Firefox profile directory.

```bat
conda activate torment
python -B tests/lock_checks.py
node tests/browser.mjs PROFILE PORT locks
```

## Flow lab · 24 December 2026

The [independent checks](tests/flow_checks.mjs) compared the current detector and center values with all 6,000 samples across three SIMS references. The maximum pair errors over 1,999 pairs per seed agreed with [notebook 033](../033_Quantum_Postulates_and_Modal_Stability/pair_errors.csv). Synthetic controls checked exact reflection averaging, Hermitian symmetry, unit trace, purity, basis changes, both detector positions, both filters, intermediate η values, missing samples and large amplitudes.

The same checks covered the scalar two-step return, a repeated-root example, the golden stability interval on 1,220 mode and memory combinations and independent transport and selection rates. The browser test exercised the five views, paired matrix export, both closure families, playback, the SIMS handoff, the loaded Observatory and viewport widths from 390 to 1,440 pixels. The existing SIMS, preview and water browser checks passed. The original eight histories and the SIMS, optical, SRG and water numerical checks passed again.

In Command Prompt with the lab running, substitute the actual port and an isolated Firefox test profile.

```bat
conda activate torment
node tests/flow_checks.mjs PORT
node tests/browser.mjs PROFILE PORT flow
```

## SIMS · 24 December 2026

The [SIMS observer](sims.py) rebuilt the 7,600 distinct histories from the three [reference tables](data/sims/). All six measurements per history matched at relative tolerance 10⁻⁹ and absolute tolerance 10⁻¹⁰. The two raw last times were compared with the replay indices multiplied by dt. Only summary values are available in the original CSVs. New per-sample results are replay observations.

The [SIMS checks](tests/sims_checks.py) verified source bytes, indexing, censored spells, the two-sample minimum, missing values, the default cutoff, the three notebook traces and the velocity identity. Both optical bands and the channel shares matched the notebook at all 2,000 samples for seeds 24, 62 and 308. The eight v4.0 histories, Observatory, existing optical probes, SRG, water and phase probes passed their regression checks. The worker checks covered the new ensemble, plasticity, original six-ray SIMS, Observatory, water, SRG and persistence.

Firefox checks covered the SIMS deep link, the two grids, all five views, last-hit and no-hit cases, threshold changes, two CSV payloads, jumps to first exits, channel isolation, the 390-pixel layout and copying controls without changing Observatory readouts. Save mode created and reopened the [18-history sweep](runs/20261224-103930-1e691a/). Preview and water modes passed on the updated application.

```bat
conda activate torment
python -B tests/sims_checks.py
python -B tests/smoke.py sims_ensemble plasticity sims live water srg persistence
```

The optional archive rebuild uses `python -B sims.py --verify-archive --workers 10` in the same environment. It writes the three derived files in `data/sims`. The browser harness uses `node tests/browser.mjs PROFILE PORT sims` with a separate Firefox test profile and the port shown by the running lab. Use `sims-save` to add another saved example.

## Water & Z · 24 December 2026

The [water checks](tests/water_checks.py) with `--originals` verified the hashes of the three historical scripts and ran them at seed 24. All 2,400,000 individual historical phase angles matched exactly. The test compared polarity, the three regime counts and both kinds of reversal to [notebook 031](../031_Emergent_Z_and_Recursive_Water/water_seed24.csv). It checked the complete array export, neutral coherence bound and both face powers against the existing optical observer on all six histories. The restoring control is a proposed sign change. Only the historical branch has an original script.

[Probe tests](tests/water_probe.mjs) covered 6,000 triplets, swaps, rotations, normalized optical powers, the sixfold identity and directional reconstruction. The [browser check](tests/browser.mjs) in water-save mode created the bundled low-noise pair. Water mode reopened saved results through both the direct tab link and Run library, checked transfers 4 and 5, angle and time views, map controls and Observatory readouts. The 390-pixel layout fit the viewport. Preview mode checked the prior SRG and observation workflows. The numerical reference, Observatory, SRG, optical and return checks passed again alongside isolated worker smoke tests for live, water, SRG and persistence.

Use Command Prompt from this directory with the existing environment. The optional originals comparison reads the adjacent notebook folder.

```bat
conda activate torment
python -B tests\water_checks.py --originals
node tests\water_probe.mjs
```

## Numerical reference

The comparison used the author's desktop `v4.0/model_core.py` copied byte-for-byte to `v40/reference_core.py`. The app class in `v40/model_core.py` inherits the actual TORMENT step and binds the v4.0 history recorder. The test checks step identity and compares all numerical history arrays, excluding metadata, with the desktop implementation run in the same environment. Every array matched for all eight cases, including non-finite positions.

A second check compared the saved alignment NPZ files in `bottom_1` through `bottom_8` against the new runs. All finite masks matched. The largest absolute finite difference was 8.881784197001252 × 10⁻¹⁶. The test requires zero relative tolerance and absolute tolerance 10⁻¹⁴.

All rows below used seed 24, ε = 0.003, dt = 0.02 and 5,000 requested samples. Counts include the initial sample. The summary CSV's finite_last_step is zero-based.

| g | λ | Alignment samples | J samples used by linked RSB | Mean Δ |
| ---: | ---: | ---: | ---: | ---: |
| 0.6600 | 0 | 5000 | 5000 | +0.456643 |
| 0.6600 | 0.02 | 5000 | 5000 | +0.461726 |
| 0.6625 | 0 | 5000 | 5000 | −0.526421 |
| 0.6625 | 0.02 | 5000 | 5000 | +0.459921 |
| 0.6650 | 0 | 660 | 660 | −0.580716 |
| 0.6650 | 0.02 | 576 | 575 | +0.892917 |
| 0.6675 | 0 | 451 | 451 | −0.670301 |
| 0.6675 | 0.02 | 378 | 378 | +0.859482 |

The archived plots and the new traces have different durations across the last four cases. The recorder preserves all requested raw samples. The alignment report uses the original cutoff. For the sixth case the cubic J calculation first loses finiteness at index 575. Linked RSB consumes the first 575 samples in that case. This is an application rule for feeding the downstream map. It changes neither Ω nor the alignment summary. The RSB step count is independent.

## Observation checks

The saved persistence example is the fourth demonstration job. Its [settings](runs/20261224-091322-04cd67/config.json) point to the original shared state. [Observer checks](tests/observer_checks.py) compare the 5,000 optical and 300 return samples with notebook 029 at absolute tolerance 10⁻¹³. Independent checks cover direct wavelength sums at five offsets, common phase, reversal, the center and 1.5 nulls at 550 nm, channel matrix power, incomplete sources, missing RSB, invalid controls, stride, extremely small and large amplitudes and a scan with no eligible reference. The baseline files retained identical SHA-256 hashes. All 108 files in the original source manifest still match the app hashes.

The Firefox check created a persistence job in the library and verified the input ID on reuse. Preview mode checks the original axial geometry, apex contacts, shared sample cursor, phase reversal, synthetic controls, detector values, return signs and navigation from the saved scan to samples 150 and 20. The preview expects the bundled shared state and the seven-offset example as the latest jobs of their kinds. [Interpretation and scope](OBSERVATIONS.md).

## Six-state SRG replay

[Numerical tests](tests/srg_checks.py) check 12 launch and sector combinations, each with the flip enabled and disabled, against independently assembled 6 × 6 stage matrices for 120 transfers. They check the three-step raw multiplier, normalized powers, the symmetric projector, the balanced optical cycle, memory half-life, the independence of the raw amplitudes from the memory observer, exports and input bounds. All 28 rows of [notebook 030](../030_Recursive_Engines_and_Qutrip/transfer_check.csv) matched at absolute tolerance 10⁻¹³.

The Firefox check covered both diagrams, phase and stage selection, the step-3 helicity split, phase control, memory, raw norm, stepping and playback, and a 390-pixel viewport. It checked that the balanced marker luminances at steps 4 and 5 swap between 0.00810 and 0.98382 and remain invariant under the flip control. The 24- and 120-transfer saved pairs are jobs five and six. Preview mode expects an SRG pair starting in the positive helicity sector as the latest pair. The longer saved pair reopened in the browser. Large responses use HTTP/1.1 with negotiated JSON compression and chunked writes to avoid interrupted local reads. The retry for interrupted requests applies only to retrieval and unsaved calculations.

## Other checks

- Both the original golden regression and the repaired alternate harness passed. The 12 references include two expected failures. Overflow and invalid arithmetic warnings are expected for those trajectories.
- All 32 noninteractive workflows completed a smoke run. Tests used small grids where appropriate and exercised external trajectories, multiple LF warmups, regeneration, the optional suite and all six figure sets. The full 3,600-trajectory suite and other large historical sweeps were left for deliberate runs.
- All four legacy Matplotlib interfaces initialized and rendered with the off-screen Agg backend. Their individual interactive widget combinations have not all been tested in Tk.
- The launcher started the localhost server. Headless Firefox verified the shared geometry, changing scale without changing readouts or run count, view selection, a theta job, reopening a trajectory and loading the fourth alignment case. Screenshots were taken at desktop and narrow widths. A worker test checked cancellation, retention of prior inputs, a second launch and job isolation.
- All eight Observatory exports were checked in temporary folders, including full 5,000-row Ω histories, alignment lengths, Δ, J input lengths and the saved RSB energy arrays.
- These are implementation checks. They do not establish a new physical relationship between the geometry and dynamics.

## Provenance

[Source files and checksums](SOURCE_FILES.csv) covers 108 copied files. It includes every top-level Python file from `C:\Users\Notandi\Desktop\tri octa\v4.0`, its README, suite and golden references, the separate original recorder copy and selected files from `C:\TORMENT\TRIOCTAGON_new\kernel_torment` and `kernel_physics`. All copied kernel files match exactly. The app uses only the static mesh from the physics package. The two copied package READMEs describe their source packages.

The following differences are confined to the app's `v40` folder.

| File | Local change |
| --- | --- |
| model_core.py | Bind the v4.0 recorder to TORMENT's state, parameters and step. The desktop original is preserved as reference_core.py. |
| run_patch39_unified.py | Assign λ after parameter construction and forward the selected gate mode. |
| run_unified_diagnostics.py | Forward the selected gate mode. The default remains partial. |
| diagnostics.py | Guard against scalar metadata when slicing a time history. |
| heatmap_ray_alignment.py | Skip an empty pivot when no eligible data are available. |
| new_run_tests.py | Move misplaced schema checks out of the initializer and remove recursive test execution from the validator. The canonical run_tests.py remains byte-identical. |

The new catalog and job runner adapt the original functions to input forms, isolated output directories and CSV summaries. The six figure presets save each original Matplotlib display as an image. Large archives and scripts relying on external input datasets have no automatic import step.

## Repeat the checks

Open Command Prompt in this folder. These commands run offline.

```bat
conda activate torment
set PYTHONUTF8=1
set PYTHONDONTWRITEBYTECODE=1
python -B tests\reference.py "C:\Users\Notandi\Desktop\tri octa\v4.0"
python -B tests\observatory.py
python -B tests\observer_checks.py
python -B tests\srg_checks.py
python -B tests\smoke.py
python -B tests\windows.py
python -B tests\lifecycle.py
```

Omit the desktop path for a comparison with the bundled reference alone. To rerun the interactive browser check, use the bundled baseline and eight-case library with a separate, empty temporary Firefox profile. Start the server with `"Start Lab.cmd" --no-browser --port 49739` in one Command Prompt. In another, activate torment and run `node tests\browser.mjs "PATH_TO_TEMPORARY_PROFILE" 49739 preview` with an existing empty directory. The browser check uses the installed Firefox and Node 24. It expects a 5,000-sample latest Observatory run and an eight-row latest dominance scan. These tools are only needed for browser testing.
