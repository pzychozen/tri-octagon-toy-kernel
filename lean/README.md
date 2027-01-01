# Lean proofs for TriOcta Lab

[When the inner marks meet](SRG_TRANSITIONS.md) classifies geometric transitions, proves the two distance cutoffs after 322 and identifies the first square step with a nontrivial square quotient.

[When does the Euler product overcount?](SRG_EULER.md) proves the first duplicated coefficient and shows why the height exceeds the radius gap by one only at step eight.

[Moving weights and arithmetic correlations](SRG_IIID.md) checks variable amplitudes, two histories, moment compression and a finite limit for a specified infinite tail.

[Where the mirror sits](SRG_IIIB.md) checks the period-22 argument under explicit analytic hypotheses, moving observers and finite Gram tests.

[First shared heights and spectral tests](SRG_III.md) covers the closest factor pair, the unique first rank of 24, signed angular flags and finite trace criteria.

[Three starts and the signed twelfths](SRG_33.md) connects the first height of 33, the geometry of three zeros and the limits of a single return path to the SRG papers. It also covers the real crossings in the Three-Way sidepaper.

[The five Platonic solids](PLATONIC.md) adds 15 results on regular mesh counts, duality and geometry. See how a centered unit tetrahedron meets all three seams of the width-one shell, and how alternating cube corners give two tetrahedra.

[Layer stacks and guided collisions](STACK.md) adds 59 results on grid projections, clearance, first contact, equal-mass impact and the return to the guide. A near-tangent example shows exactly where the numerical filter can suppress a real crossing.

[When to ask again](INQUIRY.md) connects 40 new results to NGI 25–28. It covers the memory of excluded delays, forecasts, the price of a report and the letter missing from a synchronized playback.

[Missed contacts and mirrored packets](RECOVERY.md) adds 22 results for NGI 22. See how a repeated lower pin constrains two signs and when a missing reversal can be reconstructed.

[Pin clocks, pole parity and spring timing](LISTENING.md) adds 37 results for NGI 18–21. Find out when a return reveals its departure gap, how phase comparisons can lose a sign, and when a spring pulse can distinguish a clock offset from a delay.

[Torus return and mirrored reception](TORUS_RETURN.md) adds 107 results across eight modules. Follow the exact path from a welded gap to its destination, or see why the timing of a pole reversal can leave every eligible route unchanged.

[Memory, prediction and torus focus](NGI_FOCUS.md) covers eight additional modules, including a bound on how many vertices can lie on the same plane. The 117 named results supplement the original 236-claim register. The register tracks selected mathematical statements from the atlas. Indexing a paper does not verify all its equations.

See [further proofs](FOLLOWUP.md) for the extension from the original modules to full claim statements, including the zero-channel counterexample.

The next guides cover the [annulus and symmetry group](GEOMETRY2.md), [sphere meetings and crystal symmetries](MEETINGS.md) and [global inverse and signed grid](GRID.md).

[Theorems by module](THEOREMS.md) · [Paper and claim register](COVERAGE.md) · [Automated checks](https://github.com/pzychozen/tri-octagon-toy-kernel/actions/workflows/lean.yml) · [Run the Lab](../README.md)

Start with the fold. [`principal_closure`](TriOctagon/Shell.lean) selects $\pi/3$ from the reversed stacked-flat start. [`weld_iff`](TriOctagon/Shell.lean) tells you exactly when two of the 24 material corners coincide. The result has 18 distinct vertices, 21 edges, three faces and two nine-edge rims.

The move from geometry to dynamics requires a modeling choice. We attach one complex coordinate to each oriented tangent frame. The three-panel graph then acts on the three coordinates. The fold alone supplies neither the nonlinear amplitude update nor the harmonic-three phase rule. The [kernel guide](KERNEL.md) follows the adopted equations through the proofs, including counterexamples to stronger interpretations.

## Reading order

| Subject | Start here | Limits |
| --- | --- | --- |
| Fold, incidence, face frames and Fourier modes | [Shell and transport](SHELL.md) · [Annulus](TriOctagon/Annulus.lean) · [Attachment](ATTACHMENT.md) | The surface homeomorphism uses the specified filled octagons. |
| Alternating hexagon | [Scaffold](TriOctagon/Scaffold.lean) · [Atlas 05](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_05_reference_scaffold/TRIOCTAGON_ATLAS_05_REFERENCE_SCAFFOLD_SOURCE_PACKET_v0.1.md) | The six directed turns agree. Equal lengths require $p=\sqrt{3}s/2$. The width-one folded host has gap $s/\sqrt2$. Connectors are measurement segments. |
| Cube, crystal, spherical extensions and portal panels | [Crystal and panel guide](CRYSTAL.md) | The directions are geometric. The joint power measurement is an explicit experimental choice. |
| Discrete map, half-turn, covers, symmetry and sharp bound | [Native kernel](KERNEL.md) | Exact complex arithmetic with a specified value of the argument at zero. |
| Raw coherence and return periods | [Coherence](COHERENCE.md) | A return is assumed when deriving its phase remainder and repetitions. |
| Closed coordinates and minimum observation counts | [Retained data](NPC.md) | The minima depend on the permitted raw entries. |
| Potential descent, equality and convergence | [Coherent domain](DESCENT.md) | These theorems depend on the coefficients and the phase and radius limits. |
| Spherical intersections and lens inversion | [Rays and lenses](RAYS_AND_LENS.md) | Tangency and coincidence have different inverse limits. |
| Retained coordinates and fixed support axes | [Phase reconstruction](BEARINGS.md) and [invariant interval](ARC.md) | The initial common phase and the admitted domain are explicit. |
| Chirality, intensity, harmonic sampling, reciprocal pairs and signed grids | [Readouts](READOUTS.md) | Staged observations and committed historical averages are separate. |
| Six-site linear response | [Response](RESPONSE.md) | The supplied linearization and chosen parameter interval matter. |
| Finite-ring contraction and positive triad | [Normal modes and balance](NORMAL.md) | Linearized blocks with the current update order. |
| Native two-step mean, cubic symmetry and tilt | [Amplitude and frame tests](AMPLITUDE.md) | The native symmetry classification requires synchronization off and nonzero onsite nonlinearity. |
| Selected neighbours, compression and amplitude splitting | [Local response](NEIGHBORS.md) | These SRG research passes use different state variables and guards from the native kernel. |
| Product map and extraction | [Product](PRODUCT.md) | The left eigenfunctional condition is essential. |
| Factor grouping and the collinear shell | [Positive products](MASS.md) | The dimensional interpretation is a separate assumption. |
| Raw contributions and shifts | [Decimal products](DIGITS.md) | Carrying changes the data seen in the digits. |
| Mechanical projection, angular obstruction and feedback | [Interaction work](WORK.md) and [second gain box](FOURIERBOX.md) | The conservation law depends on the declared interaction and stores. |
| Source-off transport | [Recirculation](RECIRC.md) | Directional stocks and the finite-window deficit use the stated characteristic profiles. |
| Five-coordinate carrier and clipping | [Temporal encoding](TEMPORAL.md) | The 12-bit sign reversal is guaranteed from 64 pairs. A 63-pair witness shows the bound is sharp. |
| Input strength, snapshot fibres and lens geometry | [Readout inverses](RAYS.md) | The positive ray uses fixed coefficients. The snapshot theorem works on arbitrary complex triads. |
| Continuous clock and transverse threshold | [Clock guide](CLOCK.md) | These follow from a separate continuous field and its stated polynomial. |
| Three carrier loops | [Source and sampling](LOOPS.md) | The native step supplies an axial readout. Loading the carriers requires an explicit impulse. |
| SRG equations, simulations and spectral sum | [Reconstruction guide](REDISCOVERY.md) | Fixed linear symmetries, carried state, local mixing, inversion masks and a finite ring error bound. |
| Loaded directions and matched copies | [Switch-off experiment](SWITCH.md) | The four benchmark roots use signed rational brackets. A neutral response loses scale information. |
| Enclosing ball, tangent frames and toroidal images | [Geometry guide](GEOMETRY3.md) | The toroidal chart can include an interior sheet. Known-phase sampling recovers three intensity coefficients. |
| Native extraction and jumps | [Exchange and cadence](EXCHANGE.md) | The invariant minimum is algebraic. Corrected recovery subtracts every native baseline in the window. |
| Ring modes and PHASE returns | [Return bounds](RETURNS.md) | The regular sector and three-step remainder tests have different hypotheses. |
| Oriented oscillators | [Phase bridges](PHASE.md) | The adopted clock convention fixes the sign. A local primitive requires symmetric cross-partials. |
| Central sections, contact and chirality | [Section guide](CENTRAL.md) | The sign tests use the two stated domains. The trajectory certificate has a separate entry. |
| Carrier clearance | [Six openings](OPENING.md) | The bound applies to each opening and its own convex hull at every positive width. |
| Source law and response | [Moments and forces](MOMENTLAW.md) | Fixed-source mechanics assumes the proposed interaction energy and collision-free paths. |
| Three normal-crossing circles | [Finite contact geometry](PAIRED.md) | The selected circles cross the measurement triangles and clear the filled shell. |
| Reciprocal maps and the six patches | [Three-Way constructions](THREEWAY.md) | The two involutions act in a projective chart. The geometric link uses only finite incidence. |
| Static field energies | [Field variation](FIELDWORK.md) | The integrations use the stated decay and regularity assumptions. |
| Staged measurements | [Rank and blind inputs](RANK.md) | Rank is over the reals and depends on the input stratum. |
| Paired drives | [Signals and timing](SIGNALS.md) | Directional bias depends on temporal cross-phase. Height can resolve a calibrated complex amplitude pair. |
| Source support and first receiving | [Routes and cadence](REDISCOVERY.md) | Initial debit and gain hold on an interval that can depend on the preparation. |
| Aligned control and finite receiver | [Rim and disk](RECEIVER.md) | A single rim sample suffices in the aligned control. Latest delays agree more generally. |
| Periodic transport | [Carrier work](CARRIERWORK.md) and [two cuts](CUTS.md) | The registered cut signs and the carrier energy bound use explicitly stated solution regularity. |
| Empty and preloaded transport | [Preload and return](PRELOAD.md) | The witness uses initial carrier stock. The incoming return is measured before projection. |
| Finite history windows | [Retarded observation](WT.md) | The adjoint uses future shifts and retains the prehistory contribution to work. |
| Loop measurements | [Disk and contour bounds](LOOPBOUNDS.md) | Newton Hessian, rim circulation, area averaging and the assumptions behind the sign tests. |
| Weak carrier balance | [Spatial traces](TRACES.md) | Absolute continuity, endpoint powers and the local work equation with time-dependent tests. |
| Receiver geometry | [Point probes and routes](PROBES.md) | The 84 sites, WT paths and steady limit of the delayed vector observation. |
| Native launch | [Finite-distance sign](NATIVE_RIM.md) | Three actual source centers and weights, translation, averaging and reversal. |
| Fixed centers | [Static load](STATIC_LOAD.md) | Native increments, pair work and a matched switch-off with the proposed stores. |
| Sampling | [Exact tangent samples](SAMPLING.md) | Inverse-distance wire derivatives and the 1,024-site sign certificate. |
| Smooth sources | [Posed density](POSED_SOURCE.md) | Normalized radial profiles, mass and moment integrals of the adopted dictionary. |
| Original turning trajectory | [Turn, capture and convergence](TURNING.md) | Certified mean increments, all 50 steps, a common cone and the tail estimate for nearby entrances. |
| First entry | [The full perturbation box](FIRST_ENTRY.md) | First entry at 41 for all six coordinate perturbations up to 10⁻⁹, with the published tail still starting at 50. |
| Circular source field | [Curl and dipole](DIPOLE.md) | The axial field, the disk identity and the uniform fifth-order remainder. |
| Ridge closure | [Facet completeness](RIDGE.md) | Supporting sides, dual pivots and finite incidence checks. |
| Finite radial sources | [Energy and motion](RADIALPROFILE.md) | Exact mutual energy for separated supports and its time derivative. |
| Native potential | [Positive fixed profiles](LOCALDESCENT.md) | Local descent under the two strict spectral tests. |
| Periodic orbits | [Transverse growth](FLOQUET.md) | Restricted native derivatives, decay and neutral examples. |
| Four-update certificate | [Z and the finite band](ZCONTACT.md) | Exact starting coordinates, all five readings and finite section tests. |
| A–B outer envelope | [Chambers and event](OUTER.md) | Full support lists, transition and edge counts. |
| Frozen sources | [Static field equations](STATICFIELD.md) | Current, Fourier projection, exterior laws and the scalar inverse premise. |
| CA04 | [Return-map bounds](CA04.md) | Two rectangles, a common fixed point and five entry enclosures. |
| Aligned and chiral states | [Response and drift](DRIFTCHECKS.md) | Uniform aligned profile, coefficient orientation and small-step orders. |
| Reciprocal exchange | [Global mild dynamics](MILD.md) | Two-sided flow and energy in an isometric frame. |
| Alternating states | [Cycle lifting and attraction](ALTERNATING.md) | Native phase limits, branch joins and endpoint derivative bounds. |
| Exchange episodes | [Capacity and recovery](EPISODES.md) | Conditional finite-time thresholds and separate stock denominators. |
| Transport | [Forced intervals](SLABS.md) | Absolute continuity, energy, first exit and uniqueness. |
| Historical comparison | [Matched dynamics](HISTORICAL.md) and [axial accounting](AXIAL_LEDGER.md) | Recurrence equivalence and the seven-term identity. |
| Passive loop tables | [Saved-value checks](LOOPTABLES.md) | Exact rounding, reported differences and comparison tolerances. |
| Signed angle | [Paper F](ANGULAR.md) and [resonances](RESONANCE.md) | Native finite iterates, limiting hypotheses and exact resonance endpoints. |
| Early motion | [Carried state](EARLY_MOTION.md) and [repeated drive](SIM02.md) | Sequential reads, velocity and the scope of the saved comparisons. |
| Storage and readout | [Calibration and signed ambiguity](ACCOUNTING.md) | What a mass, energy or launch cost can determine. |
| Saved population | [Restart pulses](PULSES.md) | All four restarts by label and all 1,400 tested comparisons. |
| Carried signs | [Recorded switch tape](SWITCHES.md) | Sequential signs and 1,600 supplied random inputs. |
| Calibration and passive data | [Whole histories and nonuniqueness](BINDINGS.md) | Switching, observation, donor and receiving laws. |
| Field uniqueness | [Decay and maximum principle](STATICFIELD.md#uniqueness-on-all-of-space) | Two smooth fields with matching divergence, curl and vanishing far limits coincide. |
| Reciprocal exchange | [Periodic tent profiles](CIRCLE_EXCHANGE.md) | Concrete circle, field, drive, feedback, work and conserved storage. |
| Passive observation | [Comparison and provenance](PROTOCOL.md) | Adjacent index, residual, matched histories and the homogeneous coefficient test. |
| Alternating attractor | [Terminal interval](STRIP.md) | Direct existence, derivative bounds and convergence to a single phase. |
| Chiral drift | [Joint analytic branch](TWISTED.md) | Native jets, the cubic drift coefficient, uniform fifth-order error and aligned response signs. |
| Drive bounds | [Launch and feedback](LAUNCH.md) | General yaw, coherent power and the rescaled time derivative. |
| Return dynamics | [Clipping and chart identities](CA04.md#connecting-the-certificate-to-the-printed-map) | Exact schedule for all repeated blocks. |
| Driven transport | [Boundary histories](DRIVEN.md) | Coupled sites, delayed arrival and within-interval work. |
| Fourier entrance | [Step 301 and its tail](ENTRANCE.md) | Final update and convergence from the enclosure proved in [the trajectory proof](FLIGHT.md). |
| Angular limit | [Quotient estimates](ANGLE_RATIO.md) | Slow factor, uniform denominator bound and convergence of every fixed derivative order. |
| GM01 | [Mass calibration](MASSTEST.md) | A one-step obstruction to fixed shell mass and a test of the response law. |
| M2 | [Critical host and formal jet](M2JET.md) | Aligned host, critical crossing, cubic coefficient and independent terminal branch. |
| Transport | [Global path and energy](TIME_CHART.md) | Spatial ports, time localization, two delay lines and exact storage at every forward time. |
| Source records | [Historical operators and evidence](EVIDENCE.md) | The grid example, the 75-row census and separate checks for the saved records. |
| Inverse problem | [Independent work](CALIBRATION.md) | All two-row fits, the remaining sign ambiguity and loss of sensitivity near neutrality. |
| Fourier trajectory | [All 300 steps](FLIGHT.md) and [critical data](CRITICAL.md) | From the exact input through the trapping region and the limiting two-cycle. |
| Flow bounds | [Full trapping region](TRAP.md) and [finite-time access](STRONG_LAUNCH.md) | Two-step contraction on U+ and the strong empty-launch trajectory. |
| Native credit and recovery | [Same path](TRANSFER.md) | Debit, gain and the concentration window in the continuous exchange. |
| Nonlinear branch | [M2 to M3](ABCGRAPH.md) | A continuous branch from onset to the Fourier limit, with all 128 patches verified. |
| Receiver recovery | [Receiving episode](RECEIVING.md) | A single solution supplies all three measurement times and the stock comparisons. |
| Complete RETURN schedule | [800 updates](RETURN.md) | Recompute the two derivative rows, center defect and five Cartesian entries in Lean. |
| Native critical expansion | [M2 series](M2SERIES.md) | Taylor remainders and the actual normalized residual at onset. |
| Observation history | [Two sample lists](HISTORY_ROWS.md) | Clock and cache initialization, seven axial diagnostics and the atlas receipts. |
| Smooth static fields | [Newton inverse](NEWTON.md) · [Fourier modes](WINDOWMODE.md) | Existence, uniqueness and the nonzero spatial frequency formula. |
| Phase response | [Native insertion](PHASERESPONSE.md) · [Analytic M2 germ](M2GERM.md) | Finite phase derivatives, projected slope and a right derivative at onset. |
| Inherited results | [Triads, routes and orbits](INHERITED.md) | Screened radii and metric, pulse retiming and the single mass-shell criterion. |
| Carrier comparisons | [What survives each switch](CARRIERSWITCH.md) | Equal energy with a different Fourier successor, WT port and PHASE domain. |
| Source and receiver | [Response and ambiguity](RESPONSE.md) | Work, smooth force probes, passive histories and donor allocations. |
| Phase sensitivity | [Finite updates](PHASEFINITE.md) and [the limiting angle](PHASEUNIFORM.md) | Direct native scaling, convergence of direction and uniform perturbation estimates. |
| Onset | [Local nonlinear branch](ONSET.md) | Joint smooth division, five-coordinate exchange and a separate scalar stability theorem. |
| Supercritical flip | [Native attraction](ATTRACTION.md) | The attracting pair, common phase, signed readouts and actual two-step multiplier. |
| Nonlinear continuation | [Full connection theorem](TriOctagon/ABCCompleted.lean) | Midpoint values, parameter derivatives and state Jacobians on the original domains. |
| Full interval | [Local attraction](CORRIDOR.md) | The reflected native derivative contracts in scaled coordinates at every positive point of the connected branch. |
| Observer tests | [Historical comparisons](HISTORY_TESTS.md) | Clock rounding, hidden EMA sign, binary64 cancellation, Tower II and the frozen census. |
| Static response and switches | [Carrier and source tests](SOURCE_TESTS.md) | Mechanical response under prescribed laws and witnesses for the missing donor and feedback rules. |

The latest partial-claim guides cover [phase registration and historical comparisons](COMPARISON.md), [axial source terms and sign reversal](AXIAL_PROGRAM.md) and [the geometry and finite parts in SRG Origins](ORIGINS_NEXT.md).

## Reproduce the checks

Use a short clone path, Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or later. Run these commands from the repository root. The Lab's existing Conda environment works. The checker uses only the Python standard library.

~~~text
cd lean
python verify.py --prepare
~~~

For memory-limited machines use `python verify.py --prepare --staged` on the first build. This runs two of the three long ABC sweeps before the rest of the build. The GitHub workflow uses this option. The first run downloads the toolchain, pinned Lake packages and the mathlib cache for the imports in this project. Allow several GB of disk space. On later runs use `python verify.py`. To check only the Lean proofs and their axiom dependencies after setup, run `lake build` and `lake env lean Audit.lean`. To inspect one module use `lake build TriOctagon.Shell`.

[lean-toolchain](lean-toolchain) pins Lean 4.37.0-rc2. [lake-manifest.json](lake-manifest.json) pins mathlib and its dependencies. Keep these files together. The [GitHub workflow](../.github/workflows/lean.yml) repeats the check on relevant changes. The Lab runs independently of this directory.

## What the check establishes

1. Lake elaborates and type-checks the imported declarations. [TriOctagon.lean](TriOctagon.lean) imports every project module.
2. [Audit.lean](Audit.lean) checks the transitive axiom dependencies of declarations in those modules. The only allowed names are `propext`, `Classical.choice` and `Quot.sound`. The audit rejects project axioms and placeholder dependencies such as `sorryAx`.
3. [verify.py](verify.py) checks the names of explicitly declared public theorems against the elaborated environment. It regenerates both navigation tables in memory and fails if either differs from the committed copy. New proofs should follow the existing single-line `theorem name` declaration convention. After reviewing changes to statements and claim mappings, run `python verify.py --write`.

A theorem verifies its formal statement. Connecting a definition to a particular paper, a Python function or a physical interpretation requires separate review. Multiple lemmas can establish one research claim, and some results here arose in the Lab outside the paper catalog. The [claim register](COVERAGE.md) preserves those distinctions across all 94 indexed papers. The numerical charts, hardware interpretations and empirical claims retain their original evidence status.

## Continuing the formalization

The [proof progress and open questions](FRONTIERS.md) cover the 10 claims that began this pass with partial proofs. The [claim register](COVERAGE.md) gives each source location and proof status. [Separate record checks](EVIDENCE.md) compare the source tables and saved evidence with the pinned physics tree.

[The Fourier trajectory](FLIGHT.md) reaches the trapping region at update 301. [The onset proof](ATTRACTION.md) establishes local attraction for sufficiently small positive μ. [The continuation proof](ABCGRAPH.md) connects that pair to the Fourier limit and derives attraction on [the terminal strip](STRIP.md). [The full attraction proof](CORRIDOR.md) covers every positive parameter through the endpoint with one limiting rotation for the two subsequences.
