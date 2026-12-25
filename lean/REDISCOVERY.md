# SRG source equations and simulation reconstructions

The source families below use different states and update rules. Each module follows its linked manuscript. These results concern exact mathematics. Historical files, callback chronology and numerical endpoints have separate evidence requirements.

## SRG I

[Foundation.lean](TriOctagon/Foundation.lean) uses `TriOctagon.Foundation`.

* [SRG-I-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_I_FOUNDATIONAL_RECONSTRUCTION/publication/v0.1.1/manuscript/SRG_I_v0.1.1.tex#L337). `roots` gives the complete real solution set of y = Cₜ(y+b). The lower branch consists of every y < t when b = 0. The upper candidate φb exists exactly when φ²b ≥ t. The union is valid for every real threshold. `missing`, `continuum` and `unique` specialize the positive-threshold cases.
* [SRG-I-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_I_FOUNDATIONAL_RECONSTRUCTION/publication/v0.1.1/manuscript/SRG_I_v0.1.1.tex#L871). `exchange` and `quarter_turn` distinguish the two symmetries of the fixed-geometry linear substage on an arbitrary real vector space. Exchange requires equal diagonal blocks. A commuting quarter turn additionally requires a zero cross block. `printed_operators` reduces equality of the printed blocks to W = I on the space in question. This leaves the later schedules, compression and positional updates outside the claim.

## Simulation Reconstruction Volume I

[Motion.lean](TriOctagon/Motion.lean) uses `TriOctagon.Motion`.

* [VOL-I-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_SIMULATION_RECONSTRUCTION_VOLUME_I/publication/v0.1.1/MANUSCRIPT/sections/04_switching.tex#L247). `loss_nonneg` checks the componentwise RPCO denominator. `balance` proves the exact eight-body kinetic difference as the signed drive term plus half the squared kicks less total compression loss. The theorem works for each realized array of kicks, so varying mixed-state centroids during the sweep are allowed. `post_toggle` specializes to the signed source term with supplied displacements, gain, drive and post-toggle bits. It does not regenerate the random draws.
* [VOL-I-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_SIMULATION_RECONSTRUCTION_VOLUME_I/publication/v0.1.1/MANUSCRIPT/sections/04_switching.tex#L287). `seam` gives the integer-period displacement correction. `negative_reading`, `false_alarm` and `missed_seam` establish explicit errors of the unsigned modulo diagnostic on three-dimensional vectors. `repeated_zero` illustrates the carried-state fold for the supplied label subsequence 199, 0, 0. The [recorded restart](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_SIMULATION_RECONSTRUCTION_VOLUME_I/publication/v0.1.1/MANUSCRIPT/sections/04_switching.tex#L111) is documentary evidence. The fold does not certify the logs or recover a historical GUI sequence.

## Simulation Reconstruction Volume II

[LocalMixing.lean](TriOctagon/LocalMixing.lean) uses `TriOctagon.LocalMixing` and the exact clip parameters from [Plateaus.lean](TriOctagon/Plateaus.lean).

* [VOL-II-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_LOCAL_GEOMETRY_AND_RESONANCE_SIM04_SIM05/publication/v0.1.1/manuscript.tex#L386). `minimum_six` and `six_complete` prove that a nonempty group closed under five distinct non-self selections per member has at least six members. Equality forces every non-self selection, totaling 30.
* [VOL-II-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_LOCAL_GEOMETRY_AND_RESONANCE_SIM04_SIM05/publication/v0.1.1/manuscript.tex#L394). `normalize_step` cancels the positive gain and common offset on the unclipped branch. `seed_interval` keeps every outgoing normalized value inside any common incoming interval. Taking the extrema as endpoints applies to arbitrary sequences of eligible rows and passes.
* [VOL-II-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_LOCAL_GEOMETRY_AND_RESONANCE_SIM04_SIM05/publication/v0.1.1/manuscript.tex#L417). `infinity_uniform` gives both outgoing amplitudes for every member under the internal normalized-neighbor hypothesis. The gains and cross coefficient are common parameters of the pass. The result requires rechecking closure after positions change.

## Attractor dynamics

[Masks.lean](TriOctagon/Masks.lean) uses `TriOctagon.Masks` for [SRG-ATTR-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_ATTRACTOR_DYNAMICS/publication/v0.1/manuscript.tex#L129). The complex plane represents the two grid coordinates. `exact_centroid` works for every common strict threshold, including a percentile. Inversion pairing cancels all selected positions. A nonempty selection yields the origin and the empty selection yields `none`. `zero_drive` checks the all-zero threshold case. No result assumes that a floating-point percentile calculation keeps exact pairs.

## Quantum ring trace

[RingEstimate.lean](TriOctagon/RingEstimate.lean) proves [SRG-RING-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_QUANTUM_RING_SPECTRAL_CORRESPONDENCE/publication/v0.1/SRG_QUANTUM_RING_v0.1.tex#L288) over the manuscript's explicit Laplacian spectrum. `trace_spectrum` identifies the sum over all nonzero frequencies with the cube of the inverse square root per mode. `pairing` pairs k with N−k and counts the even midpoint once.

For L > 0 and N ≥ 3, set M = ⌊(N−1)/2⌋, Hₘ = ∑ₖ₌₁ᵐ1/k and δ = 1 for even N or 0 otherwise. `sine_excess`, `mode_bound`, `tail` and `finite_error` prove the absolute error is at most

$$L^3\left(\frac{\pi^2 H_M}{64 N^2} + \frac{1}{8\pi^3 M^2} + \frac{\delta}{8 N^3}\right).$$

`limit` proves convergence to L³ζ(3)/(4π³), using Hₘ ≤ m to show the bound tends to zero. The positive series definition of ζ(3) is shared with [the decimal contribution proof](DIGITS.md). The proof starts from the stated eigenvalues and focuses on the exponent 3/2. It does not derive the eigenbasis or cover the general-p extension.

## The advancing attractor clock

[SRG-ATTR-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_ATTRACTOR_DYNAMICS/publication/v0.1/manuscript.tex#L204) concerns one complete real trajectory with an advancing clock. The starting condition is that the first pre-remap position lies off the cylindrical axis. The Lean proof uses a contraction of the meridional coordinates directly. It avoids choosing a branch for the azimuth.

* [TorusMap.lean](TriOctagon/TorusMap.lean) stores the horizontal coordinates as one complex number and the height as a real. In the meridian w = z + iρ the remap is the exchange of the two coordinates of w/|w|, scaled by one half and translated by i. `dir_distance` controls the change of unit direction. `limit_circle` checks the exact radius (3+√3)/4 and height √(√3/2)/2. `contraction` bounds the meridional distance to this target by 4/5 times its input distance whenever |w| ≥ 2/5.
* [FadingDrive.lean](TriOctagon/FadingDrive.lean) includes all four drive terms, the cyclic cross product, the clipping denominator offset and the Euler step. `delta_le` and `delta_fades` give the uniform and summable bounds on actual increments.
* [FadingLimit.lean](TriOctagon/FadingLimit.lean) proves `Fading.endpoint` for every real α. `on_orbit` and `off_axis` keep the remap regular after admission. `radial_step` implies summability of the radial errors. `angular_step` bounds the chord distance between successive unit azimuths by a summable sequence. The horizontal direction thus converges, as does the full state. At α = 0, `zero_drive_fixed` and `distinct_endpoints` show that distinct directions on the circle survive unchanged.

This proof concerns the limit point. It does not certify the degree of a lifted phase map, the historical producer or the separate 800-update returning-clock certificate.

## Early SRG collective speed

These modules study a single update of eight three-dimensional velocities. They use exact real arithmetic in `TriOctagon.Speed`. They place no distributional assumptions on the input velocities or the population of blocks.

### [EARLY-03-01 · Driving and alignment](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/SIM03_DRIVING_GEOMETRY_AND_RESPONSE_ALIGNMENT/publication/v0.1/SRG_SIM03_DRIVING_GEOMETRY_AND_RESPONSE_ALIGNMENT_v0.1.tex#L118)

[SpeedAccount.lean](TriOctagon/SpeedAccount.lean) proves `square_balance` for the observed pre-damping vector w = v + a. Its change in squared speed splits into the squared impulse, twice the signed dot product and a subtracted nonnegative damping loss. `stable_loss` gives the algebraic form using log(1 + |wᵢ|). `speed_balance` and `eight_centres` transfer that accounting to actual speeds, including the zero-denominator cases. `variance_identity` shows exactly where covariance enters the change of population variance. It leaves the sign of that change to the inputs. The recorded signs at particular phases belong to the saved finite population.

### [EARLY-04-01 · Component profiles](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/SIM04_FINITE_STEP_COLLECTIVE_SPEED_BOUNDS/publication/v0.1/SRG_SIM04_COMPONENT_PROFILE_BOUNDS_v0.1.tex#L78)

* [Damping.lean](TriOctagon/Damping.lean) bounds the logarithmic damping slopes and proves the two secant inequalities, including intervals starting at zero.
* [Uncross.lean](TriOctagon/Uncross.lean) proves the matching inequality `uncross` by finite differences. Three comparisons sort the absolute components, preserve their transformed sums and never increase the weighted discrepancy.
* [SpeedProfile.lean](TriOctagon/SpeedProfile.lean) proves `short_chain`, bounding the absolute difference in mean damped speed by the mean sorted-profile bound P, then the signed component bound K, then the pre-damping vector gap Q. Norm projection and averaging both allow slack.
* [SpeedChain.lean](TriOctagon/SpeedChain.lean) proves `source_chain`, extending Q ≤ T ≤ Γ ≤ Ω for the common drive and the two state-dependent gains. Each geometric impulse direction must have norm at most one. `geometry_bound` checks this for normalized finite displacements. The inequalities allow equality and imply no strict contraction of the full dynamics.

### [EARLY-05-01 · Signed radial intervals](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/SIM05_SIGNED_RADIAL_CANCELLATION_BOUNDS/publication/v0.1/SRG_SIM05_SIGNED_RADIAL_INTERVALS_v0.1.tex#L164)

* [Radial.lean](TriOctagon/Radial.lean) proves `numerator_bounds` for both the single segment and its subdivision into four. The finer signed enclosure lies inside the coarser one.
* [SpeedEnvelope.lean](TriOctagon/SpeedEnvelope.lean) proves `floor_bound` and `roof_bound` for the damped norm. `radial_enclosure` handles both signs of the numerator and the all-zero denominator. `centre_bounds` intersects with the profile bound. `centre_refines` checks nesting after the intersection.
* [SignedBands.lean](TriOctagon/SignedBands.lean) proves `Band.cancellation`, the exact difference between averaging the unsigned upper bounds and taking the upper bound after signed averaging. `Band.collective` and `Band.refinement` check the inequalities in both resolutions. `pair_identity` writes population variance as the sum over ordered pairs divided by 2m², counting both orientations of each pair. The exact diagonal vanishes.

`TriOctagon.Speed.full_variance` combines these results. For any finite population of eight-centre blocks, an upper variance bound below a reference certifies decrease. A lower bound above it certifies increase. An overlapping interval leaves the sign undecided. These proofs do not replay the historical runs or certify the reported counts of successful tests.

## Volume III · Band and local fusion

[Fusion.lean](TriOctagon/Fusion.lean) and [Tower.lean](TriOctagon/Tower.lean) work one spatial coordinate at a time. Supply the selected incoming graph, incoming three-dimensional distances, positive frequency catalogue and realized noise. The two amplitude maps read the same incoming R throughout a pass. `tower_linear` and `universe_linear` prove linearity for frozen coefficients. `guard_boundary` checks the different decisions at exactly 10⁻¹⁰, and `skipped` checks empty rows. Both record functions accept the amplitude vector B after exchange. They form Q with the prescribed integer-time H and the reported H maximum, use Q for fusion, then store compressed amplitudes, noisy positions and displacement.

* [VOL-III-01 · Tower II](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_BAND_AND_LOCAL_FUSION_SIM06_SIM07/publication/v0.1-R1/manuscript.tex#L171) uses a log-frequency ratio, catalogue additions after the sine and a bound computed from the incoming amplitudes. `tower_stage` recovers the actual signed displacement after subtracting noise. `separate`, `untouched` and `commute` show why distinct bands can be processed in either order. `bridge` proves a nonzero influence from another member's changed post-local position if the receiver has nonzero Q and other band positions stay fixed, even without a local edge.
* [VOL-III-02 · Universe](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_BAND_AND_LOCAL_FUSION_SIM06_SIM07/publication/v0.1-R1/universe_sections.tex#L1) normalizes inverse distance before any frequency filtering and uses a prescribed time-only bound. `frontier` and `ordered_write` derive the earlier-Z and later-Y read rule from an ascending sweep. `universe_stage` isolates the exact correction to a simultaneous update. On two mutually selecting single-neighbor rows, `reciprocal` gives the correction 0.03² QᵢQⱼ(Yⱼ−Yᵢ). `return_visible` states when it is nonzero. `locality` proves that a selection-closed set reads no outside positions for fixed graph and Q. The unrestricted-horizon branch instead uses a common center.

These results concern the real-valued stages with supplied selections and draws. They leave the historical random stream, distance ties, the sampled maximum calculation, floating evaluation order and saved records outside the proof.

## Central-route and post-jump exchange

The following proofs use `TriOctagon.Route`. These are conditional carrier and receiver equations. The only native step is the one preceding the first exchange.

### [ROUTE-01 · Regional account](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_ROUTE_SIX_OPENING_CORRESPONDENCE/publication/v0.1/sections/03_account.tex#L75)

[Regional.lean](TriOctagon/Regional.lean) takes the two differentiable storage laws on each exchange segment, with integrable net boundary flux and external work. `sumLaw` cancels only the inside work. `exchange` integrates the result. `regional` telescopes any finite number of segments with a native jump charged to the segment ending at that jump. The left endpoint is post-jump. `covered` gives the reduced form when outside work vanishes. The trace laws are inputs. A general L² field alone does not justify the two point cuts.

### [ROUTE-02 · Distance to the entire support](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_ROUTE_SIX_OPENING_CORRESPONDENCE/publication/v0.1/sections/04_launch.tex#L22)

[CutDistance.lean](TriOctagon/CutDistance.lean) lifts both closed supports to the real line with all integer translates by L. For 0 < ε < η and 2η < L/2, `cut_distance` proves that max(|A−η|−ε, 0) is the attained minimum at either cut of offset ±A. `criterion` includes both endpoints of the zero-gap region. `nearest` gives the central gap η−ε. For a time-dependent forcing supported in this union and an initially empty carrier, `silent_pair` proves both characteristic integrals and the signed power vanish before d/c. No positive delay follows at zero gap, and the calculation makes no claim about activity starting at the endpoint.

### [ROUTE-03 · Receiving before arrival](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_ROUTE_SIX_OPENING_CORRESPONDENCE/publication/v0.1/sections/04_launch.tex#L68)

[Launch.lean](TriOctagon/Launch.lean) takes the inherited port limit y(t)/t → ηₙ m f(0), source continuity at launch, zero initial receiver and debit limits, the receiver equation and the native work law. The right-hand limits allow a finite first dwell. `receiver_state`, `native_debit` and `receiver_gain` derive the exact coefficients of t², t² and t⁴ respectively. `positive` requires nonzero initial drive and positive parameters. `before_arrival` intersects the resulting interval with the positive support delay at both cuts, including the nearest point at A = 0.

The implication holds for any launch and forcing satisfying those premises. To use it on the coupled system they must describe the same solution. Existence of that solution, the Hilbert-space port limit and its identification with the pointwise characteristic representation are inherited assumptions. No isolated point-source locality principle is inferred.

### [CADENCE-02 · First exchange after the native jump](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_F_STEPPING_EXCHANGE_CADENCE/publication/v0.1/manuscript/activity.tex#L77)

[PostJump.lean](TriOctagon/PostJump.lean) uses the actual `Bearings.phaseStep` at ε = 1/10, g = 1/60 and λ = 1/300 on (1, exp(iφ), 1) for 0 < φ ≤ 1/100. `area_pre` derives the oriented third area (284971/300000) sin φ. `gap_retained` and sine concavity yield `area_post` with factor 97/100. `ports_identity` checks the two registered raw ports. `drive_lower` proves the positive lower bound 6G²/7 · (97/100)² · (284971/300000)² sin² φ on their squared norm. For a launch whose source starts at this exact post-step output, `first_exchange` gives strictly positive native debit and receiver gain on a nonempty initial interval truncated by the dwell. The interval may depend on phase and fixed coefficients. The proof gives neither a conclusion at the next sample nor a later recovery claim.
