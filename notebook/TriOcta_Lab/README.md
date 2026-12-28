# TriOcta Lab

A local Windows application for the author's TriOcta v4.0 experiments. **One TORMENT state is shown at two sizes.** The simulation and all output stay on this machine.

**[Platonic solids](SOLIDS.md)** opens from **Solids** or [Start Solids.cmd](Start%20Solids.cmd). Try **Tetrahedron → Edge contact at 60°** to place three corners on the welded seams. Compare the five solids, inspect their duals and export their coordinates. This view uses the static shell geometry.

**[Torus return](../047_Torus_Return/README.md)** follows packets between six triangular gaps. Run [Start Return.cmd](Start%20Return.cmd) or open **Torus return**. Choose **Use seed 24** and **Exchange** to see the first reversal at tick 19. Compare own and shifted signals, then export the ledger. This observer only reads recorded states.

**[Layer stack](STACK.md)** opens from **Torus return → Stack layers** or **Observatory → Nested shells → Stack layers ↗**. Arrange up to 27 outer tori, nested Tri-Octagon kernels or pairs. Try **3 × 3 × 3**, then switch between **Side** and **Axial**. Every layer uses the same read-only replay. Save your layout before closing the Lab to reuse it on another launch.

**[Torus focus](../046_Toroidal_Focus/README.md)** is an independent workspace. Run [Start Focus.cmd](Start%20Focus.cmd) to open the three-ring experiment directly. Compare [geometry](FOCUS_FIT.md), [the proposed pressure field](FOCUS_FIELD.md) and [recorded channel balance](FOCUS_RUN.md).

## Open the lab

Two local observers open from **Cube geometry**. [Rhombi & lenses](../../experiments/NGI_20_Mirrors/README.md) compares the cube, its twelve rhombi and their lens boundaries. **Pin clocks** tracks a launch and its expected arrival. Select [Arrival pins](../../experiments/NGI_21_Spring/README.md) there to switch to the receiving side, then **Spring link** to inspect a recorded clock exchange. Choose [Missing events](../../experiments/NGI_22_Recovery/README.md) to see which hidden events the lower observer can recover. These views use recorded examples. They leave the active run unchanged.

Double-click [Start Lab.cmd](Start%20Lab.cmd). It activates the existing `torment` Conda environment and opens a local address in the default browser. Keep the console open while working. Use **Quit** after the current job finishes to stop the local server. Closing the browser tab alone leaves the server running. Its address is printed in the console.

[Observatory preview](Preview.png) · [Eight-case comparison](Comparison.png) · [Saved runs](runs/) · [Verification](VALIDATION.md)

## Math atlas

Open **Math atlas** for 14 independent instruments, including a signed crystal slice, spherical edge meetings, folded tangent vectors, cycle perturbations and continuous clocks. **Sources** searches the local concordance. [Guide and verification](ATLAS.md) · [Research findings](../045_Science_Atlas/README.md) · [Cube and crystal](../045_Science_Atlas/CubeTie.png)

## Portal gate and memory

Open **Observations → Cube geometry → Portal gate** for seven isolated tools. **Twin faces** tests a relative phase without the starting bearing. **Return trip** discards the original sender and tests whether a newly prepared inner pair can recover its sign from the outer faces. **Panel return** compares the original links with a new coherent reading along the three existing panel directions. [Late return findings](../042_Portal_Geometry/gated_pair/panels/README.md) · [Preview](PanelReturn.png)

[Guide and controls](PORTAL_GATE.md) · [Two receivers](PortalGateMirrors.png) · [Return trip](PortalGateConstantSpin.png) · [Results and limits](../042_Portal_Geometry/gated_pair/return/README.md)

## Inner gate and harmonics

Under **Observations → Cube geometry**, choose **Inner gate** or **Harmonics**. At scale 0.84 jump to 28.5°, 30° and 31.5° to watch the two inner arcs exchange roles. Choose **Triple onset** and then **3 arcs · 0.99** to see a third arc cross a finite outer panel. The workspace includes rotating rings, height and sampling controls, a paired trajectory replay, cube modes and an isolated receiver test.

[Guide and controls](HARMONICS.md) · [Panel and lens](HarmonicGate.png) · [3D contact](HarmonicGate3D.png) · [Six cuts](HarmonicGateTriple.png) · [Research record](../043_Monster_Cube/inner_gate/README.md)

## Cube geometry

Open **Cubes** in the Observatory or **Cube geometry** under Observations. [Spin & resize](CubeTwist.png) turns each cube against its own shell while maintaining contact with all three finite panels. [Your drawing](CubeDrawing.png) keeps the two rim squares over the diagonal pair. Switch to Square on rim for the literal cubes.

[Guide and equations](CUBE.md) · [Sphere and arcs](CubeArcs.png) · [Channel symmetry](CubeChannels.png) · [Boundary lab](CubeBoundary.png)

Direct links on the running lab use `#cube`, `#cube-spin`, `#cube-arcs`, `#cube-symmetry` and `#cube-network`. These local observers leave the recorded trajectory unchanged.

## Portal geometry

Try [Carrier study](PORTAL.md#carrier-study) and [Channel swap](PORTAL.md#channel-swap) under **Observations → Portal geometry**. Compare what survives a memory reset, then inspect the three peaks with [Peak timing](PortalSwap.png). The two tools use the independent historical machines.

Open **Observations → Portal geometry**. Follow the [workspace guide](PORTAL.md) to replay the [paired machines](PortalPair.png), inspect the stability map, turn or reflect A, then test B after disconnection. The memory tool includes [clock alignment](PortalClock.png) and [memory reset](PortalReset.png). These observations run in a local worker independent of the shared state.

## Dual planes

Open **Observations → Dual planes** for the March geometry scan, growth comparisons, seed matching and scalar saturation. Try **Next scale exception** from seed 24, then choose **Rank changes**.

[Walkthrough](DUAL_PLANES.md) · [Seed comparison](PlanarMatching.png) · [Checks](VALIDATION.md#dual-planes)

## Rhythm

Open **Observations → Rhythm**. Use **Harmonics** to compare a single update with two updates, **Attractors** to follow a reciprocal pair, or **Phase averaging** to compare dwell time with equal angular sampling. The latter two run independently of the recorded model.

[Walkthrough and screenshots](RHYTHM.md) · [Research 040](../040_Reciprocal_Maps_and_Toroidal_Flow/README.md) · [Checks](VALIDATION.md#rhythm)

## SRG instruments

Open **Observations → SRG instruments**. Use **Fingerprint** for the three-angle measurement, **Seed memory** to test exchange and origin recovery, **Operators → Half-turn** to replay Research 032, or **Golden tower** to inspect the driven spectrum. The instruments leave the shared state and run library unchanged.

[Instrument guide](SEED_LAB.md) · [Exchange and half-turn study](../039_Exchange_and_Half_Turn/README.md) · [Verification](VALIDATION.md#srg-instruments)

## Three-body probe

Open **Observations → Three-body probe**. Use **Compass** to compare the commanded triangle with the three received headings, **Gates** to inspect each reset, **Paired replay** to follow the two receivers, and **Response** to count valid observations after each reset.

Choose **Retention** to stop resetting the receiver at step 770. Compare the saved state with a new approach from gravity onset, or release at another reset. [Guide and screenshots](THREE_BODY.md) · [Results](data/retention.csv) · [Checks](VALIDATION.md#three-body-probe)

## Settling order

Open **Observations → Settling order** or use the shortcut from **Recursive time**. Select **200-sample reversal** and press **Switch to 30 / 7 / 60** to change the timing rule on the same 24 recordings. To use your own trajectory, choose **Current Observatory run**. The archive contains the original 34,848 seed summaries and keeps them separate from the 72 notebook controls.

[Guide and definitions](ORDERING.md) · [Components](OrderComponents.png) · [Quarter-turn](OrderTurn.png) · [Detectors](OrderCompare.png) · [Ordering atlas](OrderAtlas.png)

## Recursive time

Open **Recursive time → Paired clocks** to compare offset, shared, external and accumulated phases. **Burst replay** jumps to the peak, first backward tick and clipping. In **Gain atlas** choose a cell and press **Replay cell** to keep the full numerical coordinates. **Continuous flow** sends the local center or saddle spectrum into Reciprocal locks. This workspace runs locally in the browser and supports CSV export.

[Guide and equations](RECURSIVE_TIME.md) · [Paired clocks](TimePair.png) · [Burst replay](TimeBurst.png) · [Gain atlas](TimeAtlas.png) · [Continuous flow](TimeFlow.png)

## Flow lab

**Reciprocal locks** shows four points on one dial and their two squares on the other. Click a dial to switch conventions. **Cross the unit circle** starts at the excluded crossing. Step once in either direction to compare the two sides. Use **Open in Modes** to carry the current pair into the existing linear experiment.

[Lock guide](FLOW_LAB.md#reciprocal-locks) · [Original scan](FlowLocks.png) · [Quarter-turn](FlowPaper.png) · [Split radii](FlowSplit.png)

Start in **Flow lab → Interference**. Move **Retain η** to see the measured and filtered face powers together. **Last v ≥ 0.8 → Matrix** opens the sector comparison at the velocity crossing for seed 24. For an independent experiment try **Modes → Golden flip** or **Dual time → Compare closures**.

[Guide and formulas](FLOW_LAB.md) · [Interference](Flow.png) · [Matrix](FlowMatrix.png) · [Modes](FlowModes.png) · [Dual time](FlowDual.png) · [φ closure](FlowClosure.png)

## SIMS

Open **SIMS → 24 · Alternating power**. Switch to **Optics** to inspect the two faces at x = 1 and 1.5, then use **Velocity → Last hit** to revisit the transition. **Ensemble** compares paired seeds as you move the survival horizon. **Coherence** separates confirmed low spells and numerical exits. **New ensemble** opens a custom sweep.

[Study guide](SIMS.md) · [Grid](SIMS.png) · [Velocity](SIMS_Velocity.png) · [Alternation](SIMS_Alternation.png) · [Optics](SIMS_Optics.png) · [Coherence](SIMS_Coherence.png)

## Water & Z

Open **Water & Z** for the three paired water histories. The same probe also reads the balanced SRG replay or the currently loaded Ω. Try **Neutral faces**, then **Emergent Z → Angle**. **Swap channels 2 and 3** exchanges the faces. **Rotate all phases 60°** reverses the signed sheet.

[Guide](WATER_AND_Z.md) · [Domain maps](Water.png) · [Neutral faces](WaterFaces.png) · [Signed sheet](Height.png) · [Sixfold projection](Squared.png) · [Symmetry cycle](Cycle.png)

## SRG replay

Open **SRG replay** to inspect the historical November six-state operator. Toggle **Helicity flip** at step 3 or select **Balanced → Color fields** and watch steps 3–5. **Save both controls** records paired histories. The two new example pairs are already in Run library. The replay is independent of the Observatory.

[Replay guide](SRG_REPLAY.md) · [Six-state view](SRG_Replay.png) · [Color fields](SRG_Fields.png) · [Memory probe](SRG_Memory.png)

## Observations

Open **Observations** for [Dual tetrahedra](Optics.png) and [Forward–backward](Returns.png). Use **Persistence scan** to compare the optical signatures across a recording. All three read completed trajectories. The saved [example scan](Persistence.png) in Run library lets you open individual samples using **First flip** or **Peak |ΔY|**.

[Step-by-step guide, sources, formulas and limits](OBSERVATIONS.md) · [Original 45° construction](Triangles.png)

## A first comparison

1. Open **Observatory**. The saved seed 24 example starts at sample 100, time 2.00. Play, step, drag the time slider or click the plot. Click a legend entry to hide a trace. The state column follows the selected sample.
2. Drag the folded Tri-Octagon to orbit. Scroll to zoom. Toggle each shell or the phase spokes, and move the inner scale. **Reset view** restores the camera. All of these controls leave the recorded history unchanged.
3. Open **Run library → Geometric dominance**. **Plot** shows the alignment figure for a row. **Load** fills the Observatory controls. Press **Run model** to calculate and save the corresponding full trajectory. Until it finishes, the label over the drawing identifies the displayed run.
4. Compare the two rows with g = 0.6625, ε = 0.003 and λ = 0 or 0.02. Their mean Δ values are −0.526421 and +0.459921. Both have 5,000 samples. The sign change belongs to these two parameter settings. Both shells always show the same sample.
5. Switch to **Torus**, **Z paths** or **RSB**. Z paths use a common plotting scale over the latest 300 samples. The RSB panel uses its own step axis. Each column displays energy relative to that step's brightest band.

## What the two shells mean

The author chose one shared state on 24 December 2026. The three complex components of Ω advance once per TORMENT step. The v4.0 recorder samples the current state **before** that update, including the initial row at t = 0.

The folded geometry comes from `kernel_physics/geometry.py`, Paper C. Its three octagons share seams, with 18 vertices and 21 distinct edges. The outer width is 1.00. Each inner vertex is C + s(V − C) about the existing centroid C. The renderer uses centered coordinates and the same orientation for both copies. I chose **s = 0.84** for visibility. The slider covers 0.50–0.99. There is no new coupling, time offset, energy term or second evolving Ω. Resizing has no effect on the scan parameters or outputs.

The spokes assign channels A, B and C to the three panels in mesh order. Each displays arg Ω on a local horizontal edge direction and the vertical axis. This display convention is separate from the v4.0 external lane probes. Those use YZ, XZ and XY for channels 0, 1 and 2 respectively in `trajectory_logging.py`.

### Reading a trajectory

- **Dominance** uses Δ = dot_vec_macro − dot_vec_chiral. The macro and chiral traces are alignments with the blended vector. The v4.0 unit-vector helper returns a zero vector for very small norms (threshold 10⁻¹²). A zero alignment value alone does not establish a right angle.
- **Initial Ω** offers the normalized alignment initialization, UI normalization with a small denominator offset, or the raw Gaussian draw scaled by 0.1. The seed 24 presets use alignment initialization and the theta-scaled triplet. The other historical programs retain their own initializations. The soft α control applies to the soft triplet.
- **Noise** on Ω enters the evolution. Readout noise affects the observed J, κ and z traces only. Sector count for the model and gate sector count are separate v4.0 inputs.
- **Gates and slips** are observations on recorded samples. The overlay begins gate checks at index 1. The channel mask uses A = 1, B = 2, C = 4 and adds the active bits. A value of 7 means all three. The dedicated emission and regeneration runners retain their own event loops.
- **RSB** is downstream. When linked, the v4.0 `tri_to_rsb_params` map takes the contiguous finite part of J starting at index 0 and computes effective α, μ and γ. The state panel shows the number of J samples used. Uncheck the link to set free parameters. RSB does not feed back into TORMENT.
- **Finite prefix** follows the alignment diagnostic's last jointly finite time, three dots, z and κ. Other observables can lose finiteness earlier. The browser displays missing readings as gaps or dashes. The full raw history is preserved. A finished job can include a numerical boundary.

## Scans and outputs

Open **Scans**. Lists take commas or spaces. Numerical settings are specific to the selected program. The defaults keep exploratory jobs modest. One job runs at a time. **Stop run** retains partial files. **Reuse inputs** restores settings without overwriting previous results.

| Area | Choices |
| --- | --- |
| Observations | Structural persistence over a saved run, with per-sample and return-channel CSV exports |
| SRG control pair | Save the fixed six-state trajectory with and without helicity exchange, including intermediate stages |
| Dominance and stability | Geometric dominance, grid, random and wide scans, boundary bisection, plasticity, SIMS ensemble, chirality and theta ladder |
| Events and geometry | Emission and regeneration, phase triad and lane probes, unified diagnostics with optional latent foreclosure, fixed-duration suite, SIMS |
| Diagnostics | Initial conditions, corridor spectroscopy, long-time stability, measurement noise, Z spike, chiral side and sanity reports |
| Spectral branching | Phase diagram and five-parameter grid over seeds |
| Figure sets | Standard simulation, chirality lab, Laplacian and linearization, RSB entropy, band trajectories and waterfall |
| Verification | Twelve-case golden regression |
| Desktop windows | TriOcta + RSB, 3D torus, Live controls and Original toy lab. Close the Matplotlib window to finish the job. |

The **Fixed-duration suite** reproduces the grid in `v40/run_suite.ps1` with seeds **0–99** and duration **1000**, leaving its other defaults in place. Three time steps × three gap widths × four coherence choices × 100 seeds gives 3,600 trajectories. This is a large job. The starting form uses one seed and duration 10. Enable external trajectories in **Phase triad & lane probes** for the downstream ray analysis. Some combinations produce no emitted trajectories.

Each job gets a unique directory under [runs](runs/). It includes `config.json`, `run.log` and a status file. **Open folder** goes to that job. The preview shows up to 100 CSV rows. The download link gives the complete file.

| Observatory file | Contents |
| --- | --- |
| `history.npz` | Untrimmed numerical history arrays, including complex Ω and non-finite values |
| `result.json` | Playback data, parameters, recorder metadata and summary. Missing numbers are null. |
| `trace.csv`, `events.csv` | Recorded observables through the alignment cutoff and rows with nonzero channel masks |
| `summary.csv` | Inputs and run statistics |
| `rsb.npz`, `spectrum.csv` | Optional spectral history, energy and diagnostics |

Geometric dominance produces a combined [summary](runs/20261224-075852-a31bc7/summary.csv) and per-case figures and arrays. The library also contains a baseline Observatory run and a short theta scan. **Open trajectory** replays a saved Observatory run immediately.

## Sources and scope

[Source manifest](SOURCE_FILES.csv) records paths and SHA-256 values for the locally copied files. The application reads its own copies at runtime. The source directories and accepted reference are unchanged. See [Verification](VALIDATION.md) for the six local adaptations and test scope.

The app exposes 34 noninteractive workflows including the Observatory, plus four original desktop interfaces. The v4.0 folder also preserves standalone analysis and plotting utilities. Some expect pre-existing datasets or specific working directories. The original bulk output folders are outside this app. There is no claim of validation for every standalone utility or every parameter combination.
