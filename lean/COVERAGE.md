# Claim register

The portable [Science Atlas](../notebook/045_Science_Atlas/README.md) has 94 paper records and 236 linked claims at [`83a7c0f5`](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7). Each claim ID links to the first cited source location. The full premises, other sources and exclusions are in the Lab’s Sources view.

- **Exact · 181** means Lean proves the stated mathematical result under the recorded premises.
- **Part · 1** identifies the narrower result shown in the row.
- **Pending · 54** means no proof is assigned here. This includes open questions, proposed physical laws, historical accounts, numerical observations and engineering records. Some need evidence or a choice of model before they can be formalized.

Matching a research claim to a formal statement requires judgment. The build checks the linked names against Lean. The [theorem index](THEOREMS.md) also includes results outside this catalog, such as the clock threshold and three-panel measurement. A source display, label or equation is not a theorem count.

## [A · Cycle-Covering Dynamics of a Three-State Nonlinear Kernel](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_A/publication/paper_A_publication.md)

native · publication 1.0 / science 0.5.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [A-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_A/publication/paper_A_publication.md#L91) | Exact | The cycle-Laplacian intertwining holds exactly for divisor covers; invariant images have the separately specified exceptional (3,2) case. | [`Cover.intertwining_iff`](TriOctagon/Cover.lean#L97), [`Cover.all_invariant`](TriOctagon/Cover.lean#L189), [`Cover.exception`](TriOctagon/Cover.lean#L121) Positive sizes with both incidences counted. |
| [A-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_A/publication/paper_A_publication.md#L194) | Exact | For M=3q the nonlinear ring map restricts exactly to the triad map on the three-periodic sector. | [`Cover.pull_inj`](TriOctagon/Cover.lean#L23), [`Cover.iterate_cover`](TriOctagon/Cover.lean#L53), [`Cover.twelve`](TriOctagon/Cover.lean#L59) The wells repeat with the input. |
| [A-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_A/publication/paper_A_publication.md#L257) | Pending | Linear transverse spectral tests and nonlinear attraction require different hypotheses; the reported stable parameter region is bounded numerical evidence. |  — |

## [B · Triadic Chirality and Orientation Geometry](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_B/publication/v0.1.2/paper_B_final.tex)

geometry · v0.1.2

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [B-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_B/publication/v0.1.2/paper_B_final.tex#L224) | Exact | Matched transport makes the labelled tangent representation compatible with the existing complex-state algebra. | [`Attachment.read_embed`](TriOctagon/Attachment.lean#L91), [`Attachment.embed_read`](TriOctagon/Attachment.lean#L95), [`Attachment.transport_commutes`](TriOctagon/Attachment.lean#L57), [`Attachment.conjugacy`](TriOctagon/Attachment.lean#L167), [`Attachment.iterates`](TriOctagon/Attachment.lean#L171) Matched tangent representation and the transported step on all states. |
| [B-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_B/publication/v0.1.2/paper_B_final.tex#L283) | Exact | Complex pair areas become signed areas after matched transport; their channel and spatial transformation laws must be distinguished. | [`Transport.signed_area`](TriOctagon/Transport.lean#L133), [`Equivariance.transported_pair`](TriOctagon/Equivariance.lean#L28), [`Equivariance.channel_swap`](TriOctagon/Equivariance.lean#L32), [`Equivariance.all_words`](TriOctagon/Equivariance.lean#L263) Signed transported area, label swaps and induced axial action. |

## [C · Exact Geometry of the Folded Tri-Octagon Module](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_C/publication/v1.0.1/PAPER_C_EXACT_TRIOCTAGON_GEOMETRY_PUBLICATION_v1.0.1.md)

geometry · v1.0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [C-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_C/publication/v1.0.1/PAPER_C_EXACT_TRIOCTAGON_GEOMETRY_PUBLICATION_v1.0.1.md#L137) | Exact | The specified welded shell has 18 vertices, 21 edges, three faces and two nine-edge boundary loops, hence annular topology. | [`Shell.counts`](TriOctagon/Shell.lean#L51), [`Shell.two_simple_rims`](TriOctagon/Shell.lean#L72), [`Annulus.cylinder_injective`](TriOctagon/Annulus.lean#L104), [`Annulus.cylinder_surjective`](TriOctagon/Annulus.lean#L112), [`Annulus.cylinder_continuous`](TriOctagon/Annulus.lean#L128), [`Annulus.surface_compact`](TriOctagon/Annulus.lean#L148) The annulus homeomorphism uses the actual filled panels. |
| [C-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_C/publication/v1.0.1/PAPER_C_EXACT_TRIOCTAGON_GEOMETRY_PUBLICATION_v1.0.1.md#L287) | Exact | The folded-shell symmetry is classified for the specified finite geometry, with the full D3h upper bound proved analytically. | [`ShellGroup.classification`](TriOctagon/ShellGroup.lean#L256), [`ShellGroup.symmetry_order`](TriOctagon/ShellGroup.lean#L307), [`ShellGroup.action_compose`](TriOctagon/ShellGroup.lean#L41), [`ShellGroup.vertex_symmetry_iff`](TriOctagon/ShellGroup.lean#L604) The twelve actions on the surface and the corresponding vertex-only characterization. |

## [D · Tri-Octagon Reference-Scaffold Geometry](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_D/v0.1.1/PAPER_D_REFERENCE_SCAFFOLD_v0.1.1.md)

geometry · v0.1.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [D-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_D/v0.1.1/PAPER_D_REFERENCE_SCAFFOLD_v0.1.1.md#L159) | Exact | The alternating edge/connector hexagon is regular exactly when its connector length equals s. | [`Scaffold.lengths`](TriOctagon/Scaffold.lean#L41), [`Scaffold.turns`](TriOctagon/Scaffold.lean#L45), [`Scaffold.regular_radius`](TriOctagon/Scaffold.lean#L65) Equal sides in the supplied equiangular family. |
| [D-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_D/v0.1.1/PAPER_D_REFERENCE_SCAFFOLD_v0.1.1.md#L327) | Exact | Paper C belongs to the aligned measurement-polygon family at gap/s=1/sqrt(2); the regular scaffold is a distinct placement. | [`Placement.rigid`](TriOctagon/Placement.lean#L66), [`Placement.paperC`](TriOctagon/Placement.lean#L73), [`Placement.endpoints`](TriOctagon/Placement.lean#L88), [`Placement.host_gap`](TriOctagon/Placement.lean#L92) Rigid registration, all six top endpoints and the unequal gap. |

## [E · The Tri-Octagon Z Manifold](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_E/v0.1.1/PAPER_E_Z_MANIFOLD_v0.1.1.md)

observation · v0.1.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [E-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_E/v0.1.1/PAPER_E_Z_MANIFOLD_v0.1.1.md#L112) | Exact | The frozen scalar is harmonic three; the twelve-sector clock misses its continuous extrema. | [`Lens.harmonic_shift`](TriOctagon/Lens.lean#L30), [`Envelope.attained`](TriOctagon/Envelope.lean#L33), [`Envelope.default_miss`](TriOctagon/Envelope.lean#L15) Frozen nonzero amplitude and exact default lock 61/250. |
| [E-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_E/v0.1.1/PAPER_E_Z_MANIFOLD_v0.1.1.md#L247) | Exact | The chiral term is a channel-space oriented area with a Gram-determinant identity and sharp norm bound. | [`Lens.chiral_slack`](TriOctagon/Lens.lean#L87), [`Lens.chiral_bound`](TriOctagon/Lens.lean#L96), [`Lens.chiral_equality`](TriOctagon/Lens.lean#L99) Gram slack, upper bound and equality. |
| [E-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_E/v0.1.1/PAPER_E_Z_MANIFOLD_v0.1.1.md#L681) | Exact | Staged exponential decay and committed EMA are different observation laws with different long-time behavior. | [`Lens.mirror_response`](TriOctagon/Lens.lean#L206), [`Envelope.staged_limit`](TriOctagon/Envelope.lean#L38), [`Envelope.constant_limit`](TriOctagon/Envelope.lean#L54), [`Envelope.committed_limit`](TriOctagon/Envelope.lean#L65), [`Envelope.persistent_example`](TriOctagon/Envelope.lean#L71) Decay for the staged height and a nonzero limiting committed height. |

## [F · Transverse Chirality and Limiting Channel Direction](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_F/PAPER_F_PUBLICATION_v0.2.md)

native · 0.2

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [F-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_F/PAPER_F_PUBLICATION_v0.2.md#L270) | Pending | The finite-step signed angular coefficient has the h^4 sin(6 phi) form under the stated phase-off and branch hypotheses. |  — |
| [F-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_F/PAPER_F_PUBLICATION_v0.2.md#L673) | Pending | A uniform analytic linearization argument justifies the first-order phase-strength perturbation of the limiting channel angle. |  — |

## [G · Geometry-Attached Axial Observables, Period-Doubling, and Certified Entrance Capture](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex)

native · v0.1.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [G-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex#L87) | Exact | W=T C and the complementary scalar Gamma reconstruct the channel area vector; the equivariant real-linear attachment is unique up to scale. | [`Equivariance.reconstruct_all`](TriOctagon/Equivariance.lean#L118), [`Equivariance.unique_attachment`](TriOctagon/Equivariance.lean#L209), [`Equivariance.rank_two`](TriOctagon/Equivariance.lean#L153) Recovery and uniqueness up to scale within the specified equivariant class. |
| [G-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex#L258) | Pending | A certified supercritical flip produces a locally attracting alternating branch near onset, modulo common phase. |  — |
| [G-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex#L306) | Pending | At lambda_c+1/200 the exact normalized entrance reaches the inherited trapping region at update 301 and converges to a constant rotation of a full two-cycle. |  — |

## [NRG · Native Response Geometry and Spectral Circulation](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/main.tex)

response · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [NRG-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/response.tex#L57) | Exact | The homogeneous amplitude and phase responses have exact finite Fourier spectra and explicit strict normal-contraction tests. | [`Contraction.parseval`](TriOctagon/Contraction.lean#L21), [`Contraction.amplitude_modes`](TriOctagon/Contraction.lean#L77), [`Contraction.phase_modes`](TriOctagon/Contraction.lean#L84), [`Contraction.normal_test`](TriOctagon/Contraction.lean#L130) Homogeneous linear blocks on each nonempty finite ring. Phase excludes the constant mode. |
| [NRG-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/response.tex#L164) | Exact | The triad cycle-product obstruction characterizes local positive diagonal balance under its positivity hypotheses. | [`Quotient.entry_from_stages`](TriOctagon/Quotient.lean#L23), [`Balance.cycle`](TriOctagon/Balance.lean#L15), [`Balance.factorization`](TriOctagon/Balance.lean#L39), [`Balance.positivity_at_reference`](TriOctagon/Balance.lean#L51), [`Balance.local_balance`](TriOctagon/Balance.lean#L68) Positive diagonal weights near a strictly stable equal triad. The explicit test also works with the stated off-diagonal signs. |
| [NRG-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/spectral.tex#L4) | Exact | A real matrix has an SPD self-adjoint realization exactly when it is real diagonalizable with real spectrum. | [`Metrics.from_coordinates`](TriOctagon/Metrics.lean#L20), [`Metrics.square_factor`](TriOctagon/Metrics.lean#L30), [`Metrics.to_symmetric`](TriOctagon/Metrics.lean#L39), [`Metrics.spectral_coordinates`](TriOctagon/Metrics.lean#L50), [`Metrics.criterion`](TriOctagon/Metrics.lean#L62) Arbitrary finite real square matrix, with a real invertible coordinate change. The metric can mix sites. |
| [NRG-04](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/spectral.tex#L40) | Exact | The positive triad retains real transverse response spectrum even where positive diagonal balance fails. | [`Quotient.differences`](TriOctagon/Quotient.lean#L30), [`Quotient.quotient_poly`](TriOctagon/Quotient.lean#L48), [`Quotient.metric`](TriOctagon/Quotient.lean#L60), [`Quotient.nonnegative`](TriOctagon/Quotient.lean#L82), [`Quotient.repeated`](TriOctagon/Quotient.lean#L89), [`Quotient.roots`](TriOctagon/Quotient.lean#L119), [`Quotient.unbalanced`](TriOctagon/Quotient.lean#L126) Positive radii in the difference quotient. Diagonal balance can fail even with real roots. |
| [NRG-05](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/spectral.tex#L119) | Exact | Non-real Bloch modes occur for the stated larger-ring and nondegeneracy conditions; this is separate from the triad. | [`Bloch.coefficient`](TriOctagon/Bloch.lean#L33), [`Bloch.obstruction`](TriOctagon/Bloch.lean#L50), [`Bloch.imaginary`](TriOctagon/Bloch.lean#L68), [`Bloch.complex_mode`](TriOctagon/Bloch.lean#L76), [`Bloch.larger_ring`](TriOctagon/Bloch.lean#L87), [`Bloch.lift_block`](TriOctagon/Bloch.lean#L113), [`Bloch.ring_mode`](TriOctagon/Bloch.lean#L133) Nonreal mode on the stated ring of 3q sites for q at least three with distinct positive radii and the nondegenerate gain product. |
| [NRG-06](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/spectral.tex#L178) | Exact | An exact six-ring square-zero response has a real/defective/complex unfolding under the stated parameter change. | [`Unfolding.fixed_background`](TriOctagon/Unfolding.lean#L154), [`Response.characteristic_formula`](TriOctagon/Response.lean#L122), [`Unfolding.jordan`](TriOctagon/Unfolding.lean#L132), [`Unfolding.unfolding`](TriOctagon/Unfolding.lean#L107), [`Unfolding.conjugate_factors`](TriOctagon/Unfolding.lean#L22) Linearized six-ring block. An explicit window on both sides of zero and Jordan coordinates at zero. |
| [NRG-07](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/observables_closure.tex#L201) | Exact | Hermitian coherence has autonomous regular evolution; the adopted zero-stratum convention requires a separate exception. | [`Coherence.autonomous`](TriOctagon/Coherence.lean#L94), [`Coherence.regular_autonomous`](TriOctagon/Coherence.lean#L110), [`ZeroStratum.gram_regular`](TriOctagon/ZeroStratum.lean#L58), [`ZeroStratum.zero_exception`](TriOctagon/ZeroStratum.lean#L115) Equal raw inputs can give different real and complex Gram entries at a zero prestage. |

## [TURN · Transient Collective Turning and Coherent Relaxation](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/COLLECTIVE_TURNING_AND_COHERENT_RELAXATION/v0.1/main.tex)

native · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [TURN-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/COLLECTIVE_TURNING_AND_COHERENT_RELAXATION/v0.1/main.tex#L159) | Pending | A retained enclosure certifies a strict two-step turn of the complex mean while amplitude proportions change. |  — |
| [TURN-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/COLLECTIVE_TURNING_AND_COHERENT_RELAXATION/v0.1/main.tex#L239) | Exact | With synchronization off, the delayed second mean response to graph strength is an exact cubic polynomial. | [`Delayed.affine`](TriOctagon/Delayed.lean#L35), [`Delayed.first_independent`](TriOctagon/Delayed.lean#L45), [`Delayed.square`](TriOctagon/Delayed.lean#L18), [`Delayed.onsite`](TriOctagon/Delayed.lean#L25), [`Delayed.second_mean`](TriOctagon/Delayed.lean#L49) Fixed entrance, wells and onsite coefficient with synchronization disabled. The three coefficients are exact. |
| [TURN-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/COLLECTIVE_TURNING_AND_COHERENT_RELAXATION/v0.1/main.tex#L414) | Exact | At the fixed tuple the annulus/ordinary-phase-sector domain is invariant and converges to a unique cube-qualified positive amplitude profile modulo a limiting phase. | [`Arc.phase_invariant`](TriOctagon/Arc.lean#L283), [`Profile.unique_profile`](TriOctagon/Profile.lean#L97), [`NestedLimit.bearing_arc`](TriOctagon/NestedLimit.lean#L29), [`Increments.increments`](TriOctagon/Increments.lean#L54), [`Residual.residual_limit`](TriOctagon/Residual.lean#L39), [`Comparison.comparison`](TriOctagon/Comparison.lean#L46), [`Relaxation.radial_limit`](TriOctagon/Relaxation.lean#L20), [`Relaxation.relaxation`](TriOctagon/Relaxation.lean#L41) Specified cube and coherent arc at the fixed coefficients. The limiting phase can depend on the entrance. |

## [TC · Certified Capture of the Collective-Turning Trajectory](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_TURNING_CAPTURE_COMPANION/publication/v0.1/main.tex)

native · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [TC-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_TURNING_CAPTURE_COMPANION/publication/v0.1/main.tex#L96) | Pending | The original turning trajectory lies strictly inside the coherent domain at update 50, with all 150 preceding prestage components nonzero. |  — |
| [TC-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_TURNING_CAPTURE_COMPANION/publication/v0.1/main.tex#L169) | Pending | The same turning trajectory has the inherited convergence bounds with tail index j=n-50. |  — |
| [TC-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_TURNING_CAPTURE_COMPANION/publication/v0.1/main.tex#L217) | Pending | Continuity yields an open neighborhood of entrances with both a strict early turn and update-50 inclusion at the same coefficients. |  — |

## [ABC · Certified Connection from Local Period-Doubling to the Captured Alternating Cycle](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/main.tex)

native · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [ABC-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/main.tex#L365) | Pending | The local M2 germ is connected to the exact M3 endpoint cycle for every 0&lt;mu&lt;=1/200. |  — |
| [ABC-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/main.tex#L377) | Pending | The connected quotient branch lifts to primitive full-state two-cycles with a neutral common-phase family. |  — |
| [ABC-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/main.tex#L410) | Pending | The new explicit local-attraction bound holds only on 0.004999&lt;=mu&lt;=0.005. |  — |

## [NPC · Native Potential Descent and Closed Coherence Coordinates](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_POTENTIAL_AND_CLOSED_COHERENCE/publication/v0.1/manuscript/main.tex)

response · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [NPC-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_POTENTIAL_AND_CLOSED_COHERENCE/publication/v0.1/manuscript/local.tex#L19) | Pending | Strict normal stability implies local descent of the actual native potential around the admitted fixed circle. |  — |
| [NPC-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_POTENTIAL_AND_CLOSED_COHERENCE/publication/v0.1/manuscript/finite.tex#L38) | Exact | On the fixed coherent domain the native potential decreases by at least 16869/20000 times the squared prestage increment. | [`PreDescent.pre_decrease`](TriOctagon/PreDescent.lean#L86), [`SyncEdges.sync_edge`](TriOctagon/SyncEdges.lean#L78), [`Descent.sync_potential`](TriOctagon/Descent.lean#L14), [`Descent.descent`](TriOctagon/Descent.lean#L23), [`Aligned.minimum_angle`](TriOctagon/Aligned.lean#L17), [`Profile.unique_profile`](TriOctagon/Profile.lean#L97), [`Descent.equality`](TriOctagon/Descent.lean#L32), [`Descent.fixed_circle`](TriOctagon/Descent.lean#L42) At the specified tuple on the closed coherent domain. Exact decrease bound on the squared prestage increment. Equality precisely on the aligned fixed circle. |
| [NPC-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_POTENTIAL_AND_CLOSED_COHERENCE/publication/v0.1/manuscript/coordinates.tex#L114) | Exact | Three intensities and two signed pair areas determine autonomous full-coherence evolution on the exact retained image. | [`RetainedImage.joint_span`](TriOctagon/RetainedImage.lean#L32), [`NPC.recover_keep`](TriOctagon/NPC.lean#L63), [`NPC.advance_keep`](TriOctagon/NPC.lean#L71), [`NPC.retained_closed`](TriOctagon/NPC.lean#L80), [`NPC.all_steps`](TriOctagon/NPC.lean#L87) Three intensities and two signed areas at the fixed tuple. The joint arcsine span characterizes the admitted image. |
| [NPC-04](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_POTENTIAL_AND_CLOSED_COHERENCE/publication/v0.1/manuscript/retention.tex#L5) | Exact | Those retained coordinates recover the potential, every matched edge energy and the squared prestage increment. | [`NPC.matched`](TriOctagon/NPC.lean#L112), [`NPC.trace_formula`](TriOctagon/NPC.lean#L121), [`NPC.retention`](TriOctagon/NPC.lean#L137) At each admitted state, including all matched edge energies. |
| [NPC-05](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_POTENTIAL_AND_CLOSED_COHERENCE/publication/v0.1/manuscript/minimum.tex#L12) | Exact | Two additional signed raw entries are necessary and sufficient in the specified dictionary; the real-only dictionary needs three. | [`RealClosure.real_fibres`](TriOctagon/RealClosure.lean#L44), [`RealClosure.real_closed`](TriOctagon/RealClosure.lean#L71), [`RealClosure.real_energy`](TriOctagon/RealClosure.lean#L94), [`Dictionary.single_fails`](TriOctagon/Dictionary.lean#L116), [`Dictionary.signed_minimum`](TriOctagon/Dictionary.lean#L139), [`Dictionary.real_minimum`](TriOctagon/Dictionary.lean#L181) Raw off-diagonal component dictionary with the three intensities already known. |

## [PHASE · Phase Reconstruction and Stationary Support Axes](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PHASE_RECONSTRUCTION_AND_STATIONARY_SUPPORT_AXES/publication/v0.1/manuscript/main.tex)

observation · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [PHASE-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PHASE_RECONSTRUCTION_AND_STATIONARY_SUPPORT_AXES/publication/v0.1/manuscript/reconstruction.tex#L3) | Exact | Closed retained evolution plus one initial common phase reconstructs the complete native history. | [`Reconstruction.rep_props`](TriOctagon/Reconstruction.lean#L111), [`Reconstruction.next_invariant`](TriOctagon/Reconstruction.lean#L195), [`Reconstruction.lifted_update`](TriOctagon/Reconstruction.lean#L201), [`Arc.phase_inputs`](TriOctagon/Arc.lean#L293), [`Arc.exact_history`](TriOctagon/Arc.lean#L297) Every natural time with one initial bearing. The invariant interval is proved for the specified coefficients. |
| [PHASE-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PHASE_RECONSTRUCTION_AND_STATIONARY_SUPPORT_AXES/publication/v0.1/manuscript/overlap.tex#L5) | Exact | The branch-resolved adjacent-state overlap angle includes a nontrivial representative-change correction. | [`Overlap.branch_resolved`](TriOctagon/Overlap.lean#L124), [`Arc.nested_arc`](TriOctagon/Arc.lean#L266), [`Arc.exact_overlap`](TriOctagon/Arc.lean#L301), [`Arc.exact_nonidentity`](TriOctagon/Arc.lean#L306) Principal angles on the admitted arc, including a strict example at the fixed parameters. |
| [PHASE-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PHASE_RECONSTRUCTION_AND_STATIONARY_SUPPORT_AXES/publication/v0.1/manuscript/spatial.tex#L67) | Exact | Common rephasing rotates each decoded face vector around its own stationary positioned support axis. | [`Bearings.same_line`](TriOctagon/Bearings.lean#L48), [`Bearings.affine_axes`](TriOctagon/Bearings.lean#L88), [`Bearings.decode_rotation`](TriOctagon/Bearings.lean#L96), [`Bearings.positioned_endpoint`](TriOctagon/Bearings.lean#L109) One stationary support per positioned panel with the prescribed frame signs. |
| [PHASE-04](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PHASE_RECONSTRUCTION_AND_STATIONARY_SUPPORT_AXES/publication/v0.1/manuscript/rotation.tex#L5) | Exact | One state-independent proper ambient rotation implements common rephasing for all admitted states and fixed labels only at whole turns. | [`Bearings.tangent_gram`](TriOctagon/Bearings.lean#L144), [`Bearings.universal_rotation`](TriOctagon/Bearings.lean#L151) A single proper ambient rotation for every admitted state with fixed labels. |

## [RD · Local Correspondence Between In-Phase Response Asymmetry and Chiral Common-Phase Drift](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_DRIFT_CORRESPONDENCE_COMPANION/publication/v0.1/manuscript/main.tex)

response · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [RD-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_DRIFT_CORRESPONDENCE_COMPANION/publication/v0.1/manuscript/main.tex#L89) | Pending | The aligned and conjugate chiral branches share one qualitative local coefficient neighborhood uniformly over the stated h interval. |  — |
| [RD-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_DRIFT_CORRESPONDENCE_COMPANION/publication/v0.1/manuscript/main.tex#L215) | Pending | Normalized aligned response obstruction and selected chiral rate have the same alternating factor with positive analytic quotients, hence identical local zeros and signs. |  — |
| [RD-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_DRIFT_CORRESPONDENCE_COMPANION/publication/v0.1/manuscript/main.tex#L285) | Pending | The response product is order h^3 and per-update selected phase advance order h at fixed sufficiently small distinct coefficients; generator extensions handle h=0. |  — |
| [RD-04](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_DRIFT_CORRESPONDENCE_COMPANION/publication/v0.1/manuscript/main.tex#L329) | Pending | The aligned state and two conjugate chiral states at identical parameters have different signed advances, so an assigned aligned diagnostic does not select the realized advance. |  — |

## [RET · Coherence Returns and Phase-Remainder Bounds](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/COHERENCE_RETURNS_AND_PHASE_REMAINDER_BOUNDS/publication/v0.1/manuscript/main.tex)

native · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [RET-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/COHERENCE_RETURNS_AND_PHASE_REMAINDER_BOUNDS/publication/v0.1/manuscript/main.tex#L70) | Exact | Raw-coherence return is equivalent on a regular block to a unit common-phase remainder, which equivariance propagates. | [`Coherence.regular_return_iff`](TriOctagon/Coherence.lean#L143), [`Coherence.repeat_block`](TriOctagon/Coherence.lean#L128), [`Coherence.full_return_iff`](TriOctagon/Coherence.lean#L160) Conditional on regularity. Existence of a return is a separate question. |
| [RET-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/COHERENCE_RETURNS_AND_PHASE_REMAINDER_BOUNDS/publication/v0.1/manuscript/main.tex#L132) | Exact | A nonzero regular finite unit-multiplier return meeting the closed 60-degree ordinary phase sector is fixed under the stated quantitative assumptions. | [`Returning.cap_return`](TriOctagon/Returning.lean#L84), [`Sectors.strict_stage`](TriOctagon/Sectors.lean#L26), [`Sectors.interior_sync`](TriOctagon/Sectors.lean#L88), [`Sectors.strict_block`](TriOctagon/Sectors.lean#L106), [`Sectors.aligned_return`](TriOctagon/Sectors.lean#L123), [`SectorReturn.minimum_return`](TriOctagon/SectorReturn.lean#L67), [`SectorReturn.at_start`](TriOctagon/SectorReturn.lean#L88), [`SectorReturn.fixed`](TriOctagon/SectorReturn.lean#L100) Regular finite return at the specified PHASE tuple in the radius-three ball. One cyclic entrance into the closed ordinary sixty-degree sector suffices. |
| [RET-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/COHERENCE_RETURNS_AND_PHASE_REMAINDER_BOUNDS/publication/v0.1/manuscript/main.tex#L174) | Exact | The three-update remainder bound excludes the specified quarter-phase remainder mechanism, not all twelve-cycles. | [`Returning.prestage_cost`](TriOctagon/Returning.lean#L98), [`Returning.step_cost`](TriOctagon/Returning.lean#L114), [`Returning.triangle_cycle`](TriOctagon/Returning.lean#L146), [`Returning.chord`](TriOctagon/Returning.lean#L165), [`Returning.angle`](TriOctagon/Returning.lean#L172), [`Returning.exclude_quarter`](TriOctagon/Returning.lean#L190) The three-update chord and angle bounds exclude the two quarter-phase remainders only. |

## [CZ · Central Geometry, Z Readouts, and Chiral Response](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_GEOMETRY_Z_CHIRAL_RESPONSE/publication/v0.3/manuscript.tex)

observation · v0.3

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [CZ-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_GEOMETRY_Z_CHIRAL_RESPONSE/publication/v0.3/manuscript.tex#L271) | Exact | The actual twelve-edge central section has a positive minimum area; the surrounding host section has the complementary maximum. | [`Throat.area_identity`](TriOctagon/Throat.lean#L69), [`Throat.positive_wedges`](TriOctagon/Throat.lean#L56), [`Throat.actual_twist`](TriOctagon/Throat.lean#L89), [`Throat.throat`](TriOctagon/Throat.lean#L96), [`Throat.throat_height`](TriOctagon/Throat.lean#L127) From the shifted section vertices for either hand. A unique positive minimum corresponds to a complementary maximum. |
| [CZ-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_GEOMETRY_Z_CHIRAL_RESPONSE/publication/v0.3/manuscript.tex#L552) | Exact | Frozen-curve contact has an amplitude threshold distinct from discrete clock contact. | [`ContactThreshold.frozen_threshold`](TriOctagon/ContactThreshold.lean#L25), [`ContactThreshold.wave_flip`](TriOctagon/ContactThreshold.lean#L17), [`ContactThreshold.first_four`](TriOctagon/ContactThreshold.lean#L93), [`ContactThreshold.clock_contacts`](TriOctagon/ContactThreshold.lean#L120) Continuous frozen amplitude test and separate twelve-sample clock under the specified clearance hypotheses. |
| [CZ-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_GEOMETRY_Z_CHIRAL_RESPONSE/publication/v0.3/manuscript.tex#L661) | Pending | The scoped four-update enclosure places only the first observation inside the band, with subsequent observations outside. |  — |
| [CZ-04](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_GEOMETRY_Z_CHIRAL_RESPONSE/publication/v0.3/manuscript.tex#L1015) | Exact | A weighted finite-step criterion determines chiral-magnitude gain or loss; the certified domains give opposite signs. | [`ChiralStep.native_pair`](TriOctagon/ChiralStep.lean#L47), [`ChiralStep.finite_step`](TriOctagon/ChiralStep.lean#L87), [`ChiralStep.magnitude_criterion`](TriOctagon/ChiralStep.lean#L97), [`ChiralDomains.uniform_gain`](TriOctagon/ChiralDomains.lean#L196), [`ChiralDomains.uniform_loss`](TriOctagon/ChiralDomains.lean#L205) Weighted finite-step test and uniform margins on the two supplied closed domains. Entry into those domains is separate. |

## [SPHERE · Spherical Edge Extensions of the Folded Tri-Octagon](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPHERICAL_EDGE_EXTENSIONS/publication/v0.1/SPHERICAL_EDGE_EXTENSIONS_v0.1.tex)

geometry · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [SPHERE-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPHERICAL_EDGE_EXTENSIONS/publication/v0.1/SPHERICAL_EDGE_EXTENSIONS_v0.1.tex#L177) | Exact | The supporting-line family has exactly three finite coincidence radii; every other admitted radius has 42 distinct positions. | [`Meetings.exactly_three`](TriOctagon/Meetings.lean#L304), [`Meetings.radius_injective`](TriOctagon/Meetings.lean#L105), [`Meetings.distinct`](TriOctagon/Meetings.lean#L188), [`Meetings.event_counts`](TriOctagon/Meetings.lean#L289), [`Meetings.position_multiplicity`](TriOctagon/Meetings.lean#L276) Positive extension parameter in the normalized supporting-line family. |
| [SPHERE-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPHERICAL_EDGE_EXTENSIONS/publication/v0.1/SPHERICAL_EDGE_EXTENSIONS_v0.1.tex#L278) | Exact | A and B are the first subsequent and last finite meetings on every original outward supporting ray. | [`Rays.affine_position`](TriOctagon/Rays.lean#L31), [`Rays.meeting_parameter`](TriOctagon/Rays.lean#L53), [`Rays.event_on_every_ray`](TriOctagon/Rays.lean#L87), [`Rays.later_iff`](TriOctagon/Rays.lean#L127), [`Rays.first_last`](TriOctagon/Rays.lean#L141) On each original outward ray, meetings with distinct supporting lines after the initial event. |

## [OUTER · Noncollision Facet Transition and Exact Outer-Envelope Classification](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/TRIOCTAGON_OUTER_ENVELOPE_COMPANION/publication/v0.1/main.tex)

geometry · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [OUTER-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/TRIOCTAGON_OUTER_ENVELOPE_COMPANION/publication/v0.1/main.tex#L164) | Pending | The closed A-B envelope has exactly one interior combinatorial transition at t=3 h_edge; the two chambers and transition have 56, 50 and 44 facets respectively. |  — |
| [OUTER-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/TRIOCTAGON_OUTER_ENVELOPE_COMPANION/publication/v0.1/main.tex#L153) | Pending | Closure under true ridge adjacency proves completeness of an actual maximal-facet list. |  — |
| [OUTER-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/TRIOCTAGON_OUTER_ENVELOPE_COMPANION/publication/v0.1/main.tex#L188) | Pending | Six symmetry-related patches regroup at the noncollision event while 38 facets retain their label sets. |  — |
| [OUTER-04](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/TRIOCTAGON_OUTER_ENVELOPE_COMPANION/publication/v0.1/main.tex#L202) | Pending | No maximal facet in the closed A-B family has ten distinct vertices. |  — |

## [ORIG · Tri-Octagon: Geometric Origins, Normalization, and Constant Interpretations](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GEOMETRIC_ORIGINS_AND_NORMALIZATION/publication/v0.2/GEO_ORIGINS01_v0.2.tex)

history · v0.2

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [ORIG-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GEOMETRIC_ORIGINS_AND_NORMALIZATION/publication/v0.2/history.tex#L2) | Pending | The author records a geometric and symbolic route to the construction; this is motivation rather than a physical theorem. |  — |
| [ORIG-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GEOMETRIC_ORIGINS_AND_NORMALIZATION/publication/v0.2/retained_mathematics.tex#L58) | Exact | The native shell has a unique minimum enclosing ball in the stated geometry. | [`Origins.octagon_bound`](TriOctagon/Origins.lean#L18), [`Origins.centered_radius`](TriOctagon/Origins.lean#L29), [`Origins.radius_expression`](TriOctagon/Origins.lean#L37), [`Origins.centered_encloses`](TriOctagon/Origins.lean#L42), [`Origins.enclosure_bound`](TriOctagon/Origins.lean#L48), [`Origins.unique_enclosure`](TriOctagon/Origins.lean#L62) Filled faces at positive width. Balanced seam endpoints bound every ball and force the center in the equality case. |
| [ORIG-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GEOMETRIC_ORIGINS_AND_NORMALIZATION/publication/v0.2/retained_mathematics.tex#L89) | Exact | Crossing A measures a whole unit-width chord; Crossing B measures a unit-width addition at each end. | [`Origins.crossing_units`](TriOctagon/Origins.lean#L126) Whole A chord versus the unit-width addition at each end in B. |

## [LENS · Equal-Circle Lens Geometry](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/EQUAL_CIRCLE_LENS_GEOMETRY/v0.1.1/manuscript.tex)

geometry · v0.1.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [LENS-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/EQUAL_CIRCLE_LENS_GEOMETRY/v0.1.1/manuscript.tex#L159) | Exact | Joint perimeter and area determine the equal-radius lens and parents up to rigid placement and parent exchange on the nontangent family. | [`CircleLens.J_increasing`](TriOctagon/CircleLens.lean#L59), [`CircleLens.joint_inverse`](TriOctagon/CircleLens.lean#L80), [`CircleLens.rigid_placement`](TriOctagon/CircleLens.lean#L91) For positive radius and positive half-angle up to coincidence. Starts at the perimeter and area formulas. |
| [LENS-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/EQUAL_CIRCLE_LENS_GEOMETRY/v0.1.1/manuscript.tex#L259) | Exact | Tangency and coincidence have distinct inverse-conditioning behavior; uniqueness at coincidence survives a singular endpoint Jacobian. | [`CircleLens.tangent_data`](TriOctagon/CircleLens.lean#L111), [`CircleLens.coincident_data`](TriOctagon/CircleLens.lean#L114), [`CircleLens.jacobian_identity`](TriOctagon/CircleLens.lean#L195), [`CircleLens.jacobian_positive`](TriOctagon/CircleLens.lean#L207), [`CircleLens.endpoint_jacobians`](TriOctagon/CircleLens.lean#L214), [`CircleLens.tangent_condition`](TriOctagon/CircleLens.lean#L162), [`CircleLens.coincidence_condition`](TriOctagon/CircleLens.lean#L169) Distinct one-sided limits of relative angle sensitivity. Coincidence remains identifiable. |

## [TOROID · Homothetic Toroidal Models](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/HOMOTHETIC_TOROIDAL_MODELS/v0.1.1/manuscript.tex)

geometry · v0.1.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [TOROID-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/HOMOTHETIC_TOROIDAL_MODELS/v0.1.1/manuscript.tex#L216) | Exact | Full toroidal image intersection has an exact aspect-ratio interval criterion; spindle-body containment is a different condition. | [`Toroid.intersection_iff`](TriOctagon/Toroid.lean#L103), [`Toroid.horn_intersection`](TriOctagon/Toroid.lean#L192), [`Toroid.spindle_margin`](TriOctagon/Toroid.lean#L141), [`Toroid.spindle_containment`](TriOctagon/Toroid.lean#L152), [`Toroid.image_in_body`](TriOctagon/Toroid.lean#L185), [`Toroid.negative_sheet`](TriOctagon/Toroid.lean#L179) Full chart images including both signed meridians. The spindle body has a separate containment criterion. |
| [TOROID-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/HOMOTHETIC_TOROIDAL_MODELS/v0.1.1/manuscript.tex#L479) | Exact | Three known phase samples recover the three real intensity coefficients exactly under the stated nonsingularity condition. | [`ToroidSamples.intensity`](TriOctagon/ToroidSamples.lean#L22), [`ToroidSamples.special_recovery`](TriOctagon/ToroidSamples.lean#L33), [`ToroidSamples.determinant_identity`](TriOctagon/ToroidSamples.lean#L51), [`ToroidSamples.known_phase`](TriOctagon/ToroidSamples.lean#L63), [`ToroidSamples.injective_iff`](TriOctagon/ToroidSamples.lean#L79), [`ToroidSamples.distinct_mod_pi`](TriOctagon/ToroidSamples.lean#L96) Recovery of three intensity coefficients for phases distinct modulo pi. No uniqueness of the complex amplitude pair. |
| [TOROID-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/HOMOTHETIC_TOROIDAL_MODELS/v0.1.1/manuscript.tex#L569) | Exact | A nonzero continuously rotating rigid azimuthal profile is excluded only under the stated finite ring-family hypotheses. | [`ToroidRigid.exp_distinct`](TriOctagon/ToroidRigid.lean#L18), [`ToroidRigid.dominant`](TriOctagon/ToroidRigid.lean#L25), [`ToroidRigid.flat_intensity`](TriOctagon/ToroidRigid.lean#L59), [`ToroidRigid.rigid_constant`](TriOctagon/ToroidRigid.lean#L100), [`ToroidRigid.rigid_zero`](TriOctagon/ToroidRigid.lean#L141) Rigid rotation over an interval under the finite Gaussian ring family hypotheses. |

## [MEASURE · Measurement Geometry, Perspective, and Vesica Interfaces](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/MEASUREMENT_AND_CHIRAL_DRIFT/v0.1.1/measurement/manuscript.tex)

geometry · v0.1.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [MEASURE-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/MEASUREMENT_AND_CHIRAL_DRIFT/v0.1.1/measurement/manuscript.tex#L330) | Exact | At fixed nonzero extraction data the lens initializer retains only d/r, with positive scaling rays as fibers. | [`MeasureRay.derivative`](TriOctagon/MeasureRay.lean#L25), [`MeasureRay.gain_strict`](TriOctagon/MeasureRay.lean#L50), [`MeasureRay.equal_ratio`](TriOctagon/MeasureRay.lean#L65), [`MeasureRay.fixed_fibres`](TriOctagon/MeasureRay.lean#L81), [`MeasureRay.attainable`](TriOctagon/MeasureRay.lean#L95) Prescribed equal-radius lens gain on the closed ratio interval with fixed nonzero extraction. |

## [SPR · Strength-to-Pattern Conversion and Readout Identifiability](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/STRENGTH_PATTERN_IDENTIFIABILITY/v0.1/source/SPR01_STRENGTH_PATTERN_IDENTIFIABILITY_v0.1.tex)

observation · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [SPR-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/STRENGTH_PATTERN_IDENTIFIABILITY/v0.1/source/SPR01_STRENGTH_PATTERN_IDENTIFIABILITY_v0.1.tex#L135) | Exact | The signed raw output has a linear left inverse on the fixed positive input ray. | [`PositiveRay.native_output`](TriOctagon/PositiveRay.lean#L49), [`PositiveRay.raw_inverse`](TriOctagon/PositiveRay.lean#L55) Signed values after one native update with specified settings and channel order. |
| [SPR-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/STRENGTH_PATTERN_IDENTIFIABILITY/v0.1/source/SPR01_STRENGTH_PATTERN_IDENTIFIABILITY_v0.1.tex#L147) | Exact | Normalized output coherence identifies a uniquely on that ray, including its separate exceptional chart point. | [`PositiveRay.normalized_coherence`](TriOctagon/PositiveRay.lean#L85), [`PositiveRay.coherence_inverse`](TriOctagon/PositiveRay.lean#L115), [`PositiveRay.exceptional`](TriOctagon/PositiveRay.lean#L95), [`PositiveRay.coherence_identifies`](TriOctagon/PositiveRay.lean#L126) Fixed positive ray including a = 5. |
| [SPR-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/STRENGTH_PATTERN_IDENTIFIABILITY/v0.1/source/SPR01_STRENGTH_PATTERN_IDENTIFIABILITY_v0.1.tex#L175) | Exact | Two different positive inputs can give identical populations but opposite off-diagonal coherence. | [`PositiveRay.population_ambiguity`](TriOctagon/PositiveRay.lean#L140) The input strengths 2 and sqrt(382/85) give AB entries of opposite sign. |

## [SGO · Information Retention Across Geometry-Attached Observations](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GEOMETRY_ATTACHED_OBSERVATION_RETENTION/v0.1/source/SGO01_GEOMETRY_ATTACHED_OBSERVATION_RETENTION_v0.1.tex)

observation · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [SGO-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GEOMETRY_ATTACHED_OBSERVATION_RETENTION/v0.1/source/SGO01_GEOMETRY_ATTACHED_OBSERVATION_RETENTION_v0.1.tex#L190) | Exact | Output intensity is globally injective along the positive SPR family even though area and axial readouts vanish. | [`PositiveRay.output_intensity`](TriOctagon/PositiveRay.lean#L69), [`PositiveRay.intensity_difference`](TriOctagon/PositiveRay.lean#L155), [`PositiveRay.intensity_bijection`](TriOctagon/PositiveRay.lean#L173), [`PositiveRay.area_axial_zero`](TriOctagon/PositiveRay.lean#L78) Positive ray with the SPR settings. This is a one-dimensional inverse. |
| [SGO-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GEOMETRY_ATTACHED_OBSERVATION_RETENTION/v0.1/source/SGO01_GEOMETRY_ATTACHED_OBSERVATION_RETENTION_v0.1.tex#L310) | Exact | The full mathematical snapshot retains (H,beta); its fibers are a sign pair when beta is nonzero, a common-phase circle for nonzero isotropic states, and a singleton at zero. | [`Snapshot.accounting`](TriOctagon/Snapshot.lean#L23), [`Snapshot.record_iff`](TriOctagon/Snapshot.lean#L39), [`Snapshot.sign_pair`](TriOctagon/Snapshot.lean#L59), [`Snapshot.nonzero_pair`](TriOctagon/Snapshot.lean#L81), [`Snapshot.phase_circle`](TriOctagon/Snapshot.lean#L91), [`Snapshot.singleton`](TriOctagon/Snapshot.lean#L100) Exact mathematical fields. The phase circle requires a nonzero state with zero complex bilinear square. |

## [SCC · SU(3), CP, and Chirality: A Mathematical Reassessment](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SU3_CP_CHIRALITY_REASSESSMENT/v0.1/source/SCC01_SU3_CP_CHIRALITY_REASSESSMENT_v0.1.tex)

history · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [SCC-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SU3_CP_CHIRALITY_REASSESSMENT/v0.1/source/SCC01_SU3_CP_CHIRALITY_REASSESSMENT_v0.1.tex#L193) | Exact | The literal tilted-column Gram obstruction is sin(epsilon)^2 under the stated frame hypothesis; generic unitarity does not follow. | [`Tilt.frames`](TriOctagon/Tilt.lean#L20), [`Tilt.literal_direction`](TriOctagon/Tilt.lean#L28), [`Tilt.norm_middle`](TriOctagon/Tilt.lean#L35), [`Tilt.obstruction`](TriOctagon/Tilt.lean#L45), [`Tilt.orthonormal_iff`](TriOctagon/Tilt.lean#L70), [`Tilt.gram_poly`](TriOctagon/Tilt.lean#L79) In the adopted orthonormal frame for either transverse angle. The tilt obstruction vanishes precisely when sin ε = 0. |
| [SCC-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SU3_CP_CHIRALITY_REASSESSMENT/v0.1/source/SCC01_SU3_CP_CHIRALITY_REASSESSMENT_v0.1.tex#L306) | Exact | For the phase-off amplitude map, nonzero onsite nonlinearity restricts unitary complex-linear symmetries to monomial form, with further coupling restrictions. | [`Monomial.doubled`](TriOctagon/Monomial.lean#L21), [`Monomial.cubic_symmetry`](TriOctagon/Monomial.lean#L28), [`Monomial.entry_norm`](TriOctagon/Monomial.lean#L36), [`Monomial.monomial`](TriOctagon/Monomial.lean#L57), [`Monomial.coupled`](TriOctagon/Monomial.lean#L90) Phase off, nonzero onsite coefficient, with an additional common-phase and well-preserving restriction for nonzero graph coupling. |

## [HISTORY · Historical TORMENT and the Trioctagon Physics Kernel](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/KERNEL_HISTORY_AND_COMPARISON/source/KERNEL_HISTORY_AND_COMPARISON_v0.1.md)

history · 0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [HISTORY-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/KERNEL_HISTORY_AND_COMPARISON/source/KERNEL_HISTORY_AND_COMPARISON_v0.1.md#L50) | Pending | The historical comparison separates recurrence equivalence at matched coefficients from coefficient choices, observers, initialization and production-only functionality. |  — |

## [INT · Native Intensity Accounting and Conditional Carrier Crossings](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_INTENSITY_AND_CONDITIONAL_CARRIER_CROSSINGS/publication/v0.1/manuscript/main.tex)

exchange · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [INT-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_INTENSITY_AND_CONDITIONAL_CARRIER_CROSSINGS/publication/v0.1/manuscript/native.tex#L37) | Exact | Exact component and total intensity balances retain graph mismatch and the full finite-step squared increment. | [`Budget.component`](TriOctagon/Budget.lean#L57), [`Budget.component_exchange`](TriOctagon/Budget.lean#L74), [`Budget.total`](TriOctagon/Budget.lean#L81), [`Readouts.intensity_budget`](TriOctagon/Readouts.lean#L259) Per-site mismatch and whole-step budget, with the quadratic remainder. |
| [INT-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_INTENSITY_AND_CONDITIONAL_CARRIER_CROSSINGS/publication/v0.1/manuscript/geometry.tex#L78) | Exact | The conditional carrier has signed cut powers and an exact short-arc balance at its two registered host-notch contacts. | [`CutBalance.short_arc`](TriOctagon/CutBalance.lean#L23), [`CutBalance.selected`](TriOctagon/CutBalance.lean#L166), [`CutBalance.cut_geometry`](TriOctagon/CutBalance.lean#L44), [`CutBalance.outward_orientation`](TriOctagon/CutBalance.lean#L171), [`CutBalance.signed_cut`](TriOctagon/CutBalance.lean#L67), [`CutBalance.short_arc_balance`](TriOctagon/CutBalance.lean#L155), [`CutBalance.strong_balance`](TriOctagon/CutBalance.lean#L202), [`ArcTraces.traces`](TriOctagon/ArcTraces.lean#L37), [`ArcTraces.energy_integral`](TriOctagon/ArcTraces.lean#L58), [`ArcTraces.arc_ac`](TriOctagon/ArcTraces.lean#L100), [`ArcTraces.arc_ae`](TriOctagon/ArcTraces.lean#L105), [`ArcTraces.arc_integrated`](TriOctagon/ArcTraces.lean#L115) Geometric cuts and signed arc work with AC time evolution in L² and spatial H¹ representatives. Includes the a.e. and integrated identities. |

## [RECIRC · Recirculation and Diversion Accounting](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIRCULATION_AND_DIVERSION_ACCOUNTING/publication/v0.1/manuscript/main.tex)

exchange · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [RECIRC-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIRCULATION_AND_DIVERSION_ACCOUNTING/publication/v0.1/manuscript/return.tex#L22) | Exact | Source-off characteristic profiles recur after L/c and preserve directional stocks. | [`Recirc.one_turn`](TriOctagon/Recirc.lean#L62), [`Recirc.recur`](TriOctagon/Recirc.lean#L64), [`Recirc.fields_recur`](TriOctagon/Recirc.lean#L76), [`Recirc.stocks`](TriOctagon/Recirc.lean#L81) Periodic translated characteristic profiles during a source-off interval. |
| [RECIRC-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIRCULATION_AND_DIVERSION_ACCOUNTING/publication/v0.1/manuscript/return.tex#L37) | Exact | One-circuit gross cut throughput equals total storage while net throughput equals the directional-stock difference. | [`Recirc.cut_plus`](TriOctagon/Recirc.lean#L90), [`Recirc.cut_minus`](TriOctagon/Recirc.lean#L100), [`Recirc.throughput`](TriOctagon/Recirc.lean#L108), [`Recirc.field_throughput`](TriOctagon/Recirc.lean#L142), [`Recirc.repeated`](TriOctagon/Recirc.lean#L157) Oriented and gross cut integrals for the declared continuous representatives. |
| [RECIRC-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIRCULATION_AND_DIVERSION_ACCOUNTING/publication/v0.1/manuscript/diversion.tex#L45) | Exact | A finite-window return deficit can represent diversion or temporary route storage; the deficit does not identify a unique diverted fraction. | [`Recirc.return_ratio`](TriOctagon/Recirc.lean#L195), [`Recirc.deficit_split`](TriOctagon/Recirc.lean#L202), [`Recirc.two_ledgers`](TriOctagon/Recirc.lean#L211) Two admissible ledgers with identical return deficit and different diversion. |

## [RX · A Reciprocal Chiral Exchange Extension](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIPROCAL_CHIRAL_EXCHANGE/publication/v0.1/manuscript/main.tex)

exchange · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [RX-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIPROCAL_CHIRAL_EXCHANGE/publication/v0.1/manuscript/wellposed.tex#L4) | Pending | The exchange-only candidate has global forward and backward mild evolution conserving matched total trial storage. |  — |
| [RX-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIPROCAL_CHIRAL_EXCHANGE/publication/v0.1/manuscript/capacity.tex#L4) | Exact | The conserved complex bilinear invariant imposes an all-time net native extraction ceiling. | [`Capacity.bilinear`](TriOctagon/Capacity.lean#L82), [`Capacity.floor_bound`](TriOctagon/Capacity.lean#L20), [`Capacity.ceiling`](TriOctagon/Capacity.lean#L108) For all times of a global native exchange solution in the frame ending in the kernel axis. Ceiling on net native extraction. |
| [RX-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIPROCAL_CHIRAL_EXCHANGE/publication/v0.1/manuscript/hybrid.tex#L30) | Exact | The native-first hybrid changes total trial storage by exactly the native baseline increment and recovers native sampling at zero coupling. | [`Cadence.one`](TriOctagon/Cadence.lean#L19), [`Cadence.still`](TriOctagon/Cadence.lean#L58), [`Cadence.decoupled`](TriOctagon/Cadence.lean#L45) Assumes the inherited conserving exchange flow. Zero couplings give fixed core, free translation group and constant receiver between jumps. |

## [CREDIT · Same-Trajectory Native Credit](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SAME_TRAJECTORY_NATIVE_CREDIT/publication/v0.1/manuscript/main.tex)

exchange · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [CREDIT-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SAME_TRAJECTORY_NATIVE_CREDIT/publication/v0.1/manuscript/theorem.tex#L23) | Pending | One unchanged solution has initial native debit and later strict total native credit under the sufficient finite-coupling regime. |  — |

## [CAP · Recoverable Transfer and Projection Capacity](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECOVERABLE_TRANSFER_AND_PROJECTION_CAPACITY/publication/v0.1/manuscript/main.tex)

exchange · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [CAP-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECOVERABLE_TRANSFER_AND_PROJECTION_CAPACITY/publication/v0.1/manuscript/projection.tex#L20) | Exact | The projection invariant sharpens the all-time native extraction ceiling. | [`Capacity.real_form`](TriOctagon/Capacity.lean#L92), [`Capacity.projection`](TriOctagon/Capacity.lean#L97), [`Capacity.ceiling`](TriOctagon/Capacity.lean#L108) Conservation of the signed Hermitian form in the fixed kernel frame implies the joint ceiling for positive storage scale. |
| [CAP-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECOVERABLE_TRANSFER_AND_PROJECTION_CAPACITY/publication/v0.1/manuscript/projection.tex#L74) | Exact | The exact minimum on the feasible common native invariant level is max(&#124;Z&#124;,j). | [`Capacity.floor_bound`](TriOctagon/Capacity.lean#L20), [`Capacity.half_angle`](TriOctagon/Capacity.lean#L30), [`Capacity.feasible`](TriOctagon/Capacity.lean#L60), [`Capacity.attained`](TriOctagon/Capacity.lean#L41), [`Capacity.least`](TriOctagon/Capacity.lean#L68) Full common level in complex dimension three. Algebraic minimizers need not lie on a particular exchange trajectory. |
| [CAP-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECOVERABLE_TRANSFER_AND_PROJECTION_CAPACITY/publication/v0.1/manuscript/transfer.tex#L46) | Pending | The specified episode attains receiver concentration and net recovery of at least 80/81 of the stated intermediate transferred stock. |  — |

## [ACCESS · Finite-Time Access to Native Projection Capacity](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_FINITE_CAPACITY_ACCESS/publication/v0.1/manuscript/main.tex)

exchange · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [ACCESS-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_FINITE_CAPACITY_ACCESS/publication/v0.1/manuscript/theorem.tex#L8) | Pending | At t=1/nu the combined carrier-plus-receiver stock exceeds 1053/4096 of joint capacity. |  — |

## [RECEIVE · Capacity-Sized Receiving and Native Recovery](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_CAPACITY_RECEIVING_RECOVERY/publication/v0.1/manuscript/main.tex)

exchange · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [RECEIVE-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_CAPACITY_RECEIVING_RECOVERY/publication/v0.1/manuscript/theorem.tex#L31) | Pending | The same episode has receiver storage above one quarter of joint capacity and later net native recovery above 24/25 relative to each specified intermediate external stock. |  — |

## [CADENCE · Native Stepping and Exchange Cadence](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_F_STEPPING_EXCHANGE_CADENCE/publication/v0.1/manuscript/main.tex)

exchange · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [CADENCE-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_F_STEPPING_EXCHANGE_CADENCE/publication/v0.1/manuscript/accounts.tex#L1) | Exact | Finite-hybrid accounts subtract native baseline increments; the invariant floor can change at a native jump. | [`Cadence.telescope`](TriOctagon/Cadence.lean#L25), [`Cadence.recovery`](TriOctagon/Cadence.lean#L36), [`Cadence.indexed`](TriOctagon/Cadence.lean#L74), [`Cadence.moving`](TriOctagon/Cadence.lean#L69), [`Cadence.witness`](TriOctagon/Cadence.lean#L85) Finite pre-jump windows, positive initial external stock for ratios. An aligned native example moves the floor while capacity stays zero. |
| [CADENCE-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_F_STEPPING_EXCHANGE_CADENCE/publication/v0.1/manuscript/activity.tex#L77) | Exact | After the actual first native update, each admitted fixed phase has strict initial native debit and receiver gain on a sufficiently short interval. | [`PostJump.area_pre`](TriOctagon/PostJump.lean#L39), [`PostJump.gap_retained`](TriOctagon/PostJump.lean#L60), [`PostJump.area_post`](TriOctagon/PostJump.lean#L79), [`PostJump.ports_identity`](TriOctagon/PostJump.lean#L113), [`PostJump.drive_lower`](TriOctagon/PostJump.lean#L125), [`PostJump.first_exchange`](TriOctagon/PostJump.lean#L137) Native PHASE step and 0 < φ ≤ 1/100 with inherited launch premises. The positive interval is pointwise in phase and coefficients. |
| [CADENCE-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_F_STEPPING_EXCHANGE_CADENCE/publication/v0.1/manuscript/cadence.tex#L2) | Exact | As dwell tends to zero the one-step hybrid tends to the finite native update, not generally to the identity. | [`Cadence.small`](TriOctagon/Cadence.lean#L97) Right continuity at zero dwell gives the lifted native update. For a moved state the displacement per dwell diverges. |

## [ROUTE · Central-Route Accounting and Six-Opening Geometry](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_ROUTE_SIX_OPENING_CORRESPONDENCE/publication/v0.1/main.tex)

exchange · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [ROUTE-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_ROUTE_SIX_OPENING_CORRESPONDENCE/publication/v0.1/sections/03_account.tex#L75) | Exact | Exact regional work balance includes source/loading work outside the diagnostic ball as well as boundary flux and native jumps. | [`Regional.sumLaw`](TriOctagon/Regional.lean#L38), [`Regional.exchange`](TriOctagon/Regional.lean#L44), [`Regional.regional`](TriOctagon/Regional.lean#L55), [`Regional.covered`](TriOctagon/Regional.lean#L67) Local trace and global balance laws supplied. The exterior account includes work outside the ball and the native jumps. |
| [ROUTE-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_ROUTE_SIX_OPENING_CORRESPONDENCE/publication/v0.1/sections/04_launch.tex#L22) | Exact | The full cut-distance criterion includes cuts inside source support, where no positive support-distance delay follows. | [`CutDistance.lower`](TriOctagon/CutDistance.lean#L68), [`CutDistance.cut_distance`](TriOctagon/CutDistance.lean#L100), [`CutDistance.nearest`](TriOctagon/CutDistance.lean#L38), [`CutDistance.criterion`](TriOctagon/CutDistance.lean#L27), [`CutDistance.silent_pair`](TriOctagon/CutDistance.lean#L136) Minimum over the periodic cover with the stated empty characteristic and source support. No positive gap inside support. |
| [ROUTE-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_ROUTE_SIX_OPENING_CORRESPONDENCE/publication/v0.1/sections/04_launch.tex#L68) | Exact | Receiving can be positive before nearest-carrier arrival or eligible outward diagnostic-cut passage. | [`Launch.receiver_state`](TriOctagon/Launch.lean#L57), [`Launch.native_debit`](TriOctagon/Launch.lean#L66), [`Launch.receiver_gain`](TriOctagon/Launch.lean#L76), [`Launch.positive`](TriOctagon/Launch.lean#L90), [`Launch.before_arrival`](TriOctagon/Launch.lean#L107) Nonzero empty launch with the specified port equations and launch limits. Receiving precedes each strictly positive eligible arrival bound. |
| [ROUTE-04](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_ROUTE_SIX_OPENING_CORRESPONDENCE/publication/v0.1/sections/05_separation.tex#L66) | Exact | Every inherited carrier circle is separated from each central opening and its individual convex enclosure by more than 0.0594 times host width. | [`OpeningClearance.separator_bound`](TriOctagon/OpeningClearance.lean#L59), [`OpeningClearance.hull_envelope`](TriOctagon/OpeningClearance.lean#L134), [`OpeningClearance.certified_ratio`](TriOctagon/OpeningClearance.lean#L44), [`OpeningClearance.opening_clearance`](TriOctagon/OpeningClearance.lean#L165) Positive widths. Uniform separation beyond 0.0594 times width for each opening and its own convex hull. |

## [WT · Spatial Observation and Causal Transport with Storage](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/main.tex)

exchange · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [WT-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/03_observation.tex#L19) | Exact | The G history observation is a bounded causal operator with the stated clearance-controlled norm. | [`SpatialIntegral.formula`](TriOctagon/SpatialIntegral.lean#L130), [`TimeSlices.entry_value`](TriOctagon/TimeSlices.lean#L76), [`Retarded.clearance_bound`](TriOctagon/Retarded.lean#L77), [`Retarded.entry_causal`](TriOctagon/Retarded.lean#L105), [`Retarded.causal`](TriOctagon/Retarded.lean#L131) L² histories on finite spatial measures with measurable slice actions, isometric tangent map and strictly positive clearance. The output is clipped to the stated window. |
| [WT-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/03_observation.tex#L64) | Exact | The complete finite-window Hilbert adjoint includes future-shifted test data and a prehistory term in the work account. | [`Retarded.future`](TriOctagon/Retarded.lean#L93), [`Retarded.adjoint_formula`](TriOctagon/Retarded.lean#L84), [`Retarded.same_norm`](TriOctagon/Retarded.lean#L89), [`Prehistory.adjoint_support`](TriOctagon/Prehistory.lean#L39), [`Prehistory.early_window`](TriOctagon/Prehistory.lean#L56), [`Prehistory.prehistory`](TriOctagon/Prehistory.lean#L81), [`TangentRead.tangent_adjoint`](TriOctagon/TangentRead.lean#L39), [`TangentRead.shifted_test`](TriOctagon/TangentRead.lean#L47) Hilbert adjoint includes future-shifted test data, support restriction and both prehistory and forward contributions. |
| [WT-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/06_evolution.tex#L11) | Pending | The declared storage-bearing transport extension has global forward mild evolution with matched total work/storage. |  — |
| [WT-04](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/07_preparation.tex#L75) | Exact | At zero added coupling the extension recovers RX for every added-state preparation, including inactive added states. | [`ZeroPort.decoupled`](TriOctagon/ZeroPort.lean#L20), [`ZeroPort.inherited`](TriOctagon/ZeroPort.lean#L25), [`ZeroPort.separate`](TriOctagon/ZeroPort.lean#L31), [`ZeroPort.normal`](TriOctagon/ZeroPort.lean#L45), [`ZeroPort.stationary`](TriOctagon/ZeroPort.lean#L37), [`ZeroPort.transit`](TriOctagon/ZeroPort.lean#L56) Zero coupling removes feedback for arbitrary added preparations. Uses inherited uniqueness. Includes positive stationary stock in the adjoint kernel. |
| [WT-05](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/08_activity.tex#L35) | Exact | The stated carrier-preload witness yields strict receiving in the new connection. | [`Preload.early`](TriOctagon/Preload.lean#L20), [`Preload.reaches`](TriOctagon/Preload.lean#L31), [`Preload.scalar`](TriOctagon/Preload.lean#L52), [`Preload.receiving`](TriOctagon/Preload.lean#L134) From the specified carrier preload, early uniform convergence, integrating-factor formula and conserved total. Strict receiving just after the first transit. |
| [WT-06](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/08_activity.tex#L62) | Exact | The same scoped witness produces later incoming boundary activity without establishing nonzero projected feedback or native recovery. | [`Preload.early_forcing`](TriOctagon/Preload.lean#L163), [`Preload.elapsed`](TriOctagon/Preload.lean#L153), [`Preload.backward`](TriOctagon/Preload.lean#L101), [`Preload.active`](TriOctagon/Preload.lean#L123), [`Preload.return_energy`](TriOctagon/Preload.lean#L176) Witness characteristic and stated early envelope. Nonzero return in the double-delay interval, a.e. in time for energy traces. No inference of projected feedback. |

## [THREE-I · Three-Way I: Reconstruction](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/three_way_reconstruction/source/main.tex)

history · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [THREE-I-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/three_way_reconstruction/source/02_quotient_scaling.tex#L5) | Exact | The generic reduced Three-Way map admits the stated Klein-four normalization with explicit involutions. | [`Klein.involutions`](TriOctagon/Klein.lean#L24), [`Klein.fibres`](TriOctagon/Klein.lean#L29), [`Klein.coherent`](TriOctagon/Klein.lean#L38), [`Klein.change_variables`](TriOctagon/Klein.lean#L46), [`Klein.invertible`](TriOctagon/Klein.lean#L54), [`Klein.normalized`](TriOctagon/Klein.lean#L66), [`Klein.constant`](TriOctagon/Klein.lean#L34), [`Klein.klein_four`](TriOctagon/Klein.lean#L77), [`Klein.four_distinct`](TriOctagon/Klein.lean#L81) Homogeneous identities at nonzero discriminant with a coherent square root. Includes the A = 1 constant rational specialization. |

## [THREE-II · Three-Way II: Reciprocal Hierarchy](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/three_way_reciprocal_hierarchy/source/main.tex)

history · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [THREE-II-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/three_way_reciprocal_hierarchy/source/06_bridge.tex#L94) | Exact | The retained bridge supplies a finite S3 action/incidence correspondence, not a native physical evolution. | [`Patches.rotate_face`](TriOctagon/Patches.lean#L34), [`Patches.reverse_face`](TriOctagon/Patches.lean#L42), [`Patches.action`](TriOctagon/Patches.lean#L54), [`Patches.incidence`](TriOctagon/Patches.lean#L59), [`Patches.ordered_pair`](TriOctagon/Patches.lean#L65), [`Patches.normal_words`](TriOctagon/Patches.lean#L73), [`Patches.regular`](TriOctagon/Patches.lean#L77) Finite S3 action on the six whole measurement patches with the chosen label and orientation. No continuous calibration or evolution follows. |

## [SRG-I · SRG-I: Foundational Reconstruction](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_I_FOUNDATIONAL_RECONSTRUCTION/publication/v0.1.1/manuscript/SRG_I_v0.1.1.tex)

srg · v0.1.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [SRG-I-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_I_FOUNDATIONAL_RECONSTRUCTION/publication/v0.1.1/manuscript/SRG_I_v0.1.1.tex#L337) | Exact | The implicit scalar successor problem has a complete branch classification, including missing and nonunique successors. | [`Foundation.roots`](TriOctagon/Foundation.lean#L33), [`Foundation.missing`](TriOctagon/Foundation.lean#L49), [`Foundation.continuum`](TriOctagon/Foundation.lean#L58), [`Foundation.unique`](TriOctagon/Foundation.lean#L62) All real branches of the implicit successor. Includes the positive threshold cases with absent or nonunique successors. |
| [SRG-I-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_I_FOUNDATIONAL_RECONSTRUCTION/publication/v0.1.1/manuscript/SRG_I_v0.1.1.tex#L871) | Exact | Sector exchange and quarter-turn commutation require distinct operator conditions. | [`Foundation.exchange`](TriOctagon/Foundation.lean#L74), [`Foundation.quarter_turn`](TriOctagon/Foundation.lean#L83), [`Foundation.printed_operators`](TriOctagon/Foundation.lean#L97) Fixed linear substage. The quarter turn also requires the cross block to vanish. |

## [SRG-ORIG · SRG Origins: From Geometry to Recursive Operators](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_ORIGINS_FROM_GEOMETRY_TO_RECURSION/publication/v0.1.1/manuscript/SRG_ORIGINS_v0.1.1.tex)

srg · v0.1.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [SRG-ORIG-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_ORIGINS_FROM_GEOMETRY_TO_RECURSION/publication/v0.1.1/manuscript/SRG_ORIGINS_v0.1.1.tex#L339) | Pending | The operator lineage distinguishes geometry, chosen constants, fixed transfer, grid compression and moving-particle variants. |  — |

## [SRG-GEO · SRG Geometry: Local Response, Neighbor Exchange, and Compression](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_GEOMETRY_LOCAL_RESPONSE/publication/v0.1/manuscript/SRG_GEOMETRY_v0.1.tex)

srg · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [SRG-GEO-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_GEOMETRY_LOCAL_RESPONSE/publication/v0.1/manuscript/SRG_GEOMETRY_v0.1.tex#L302) | Exact | Within a fixed selected-neighbor region, the normalized geometry response has an exact differential law. | [`Neighbors.distance_derivative`](TriOctagon/Neighbors.lean#L31), [`Neighbors.normalized_derivative`](TriOctagon/Neighbors.lean#L81), [`Neighbors.row_derivative`](TriOctagon/Neighbors.lean#L97) Fixed selected list and differentiable positive distances. Includes the normalization derivative. |
| [SRG-GEO-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_GEOMETRY_LOCAL_RESPONSE/publication/v0.1/manuscript/SRG_GEOMETRY_v0.1.tex#L492) | Exact | An isolated neighbor exchange has an exact jump including the selected enhanced-addition term. | [`Neighbors.side_limit`](TriOctagon/Neighbors.lean#L119), [`Neighbors.candidate_limit`](TriOctagon/Neighbors.lean#L136), [`Neighbors.exchange_contrast`](TriOctagon/Neighbors.lean#L125), [`Neighbors.exchange_jump`](TriOctagon/Neighbors.lean#L145), [`Neighbors.no_jump`](TriOctagon/Neighbors.lean#L152) One isolated exchange with prescribed limiting candidate terms, including the list enhancement. |
| [SRG-GEO-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_GEOMETRY_LOCAL_RESPONSE/publication/v0.1/manuscript/SRG_GEOMETRY_v0.1.tex#L568) | Exact | Distinct nonzero limiting inputs have equal compressed outputs exactly on common signed plateau branches. | [`Plateaus.log_branch`](TriOctagon/Plateaus.lean#L49), [`Plateaus.continuous_nonzero`](TriOctagon/Plateaus.lean#L139), [`Plateaus.same_plateau`](TriOctagon/Plateaus.lean#L110), [`Plateaus.interior_difference`](TriOctagon/Plateaus.lean#L125), [`Plateaus.jump_limit`](TriOctagon/Plateaus.lean#L150) Signed compression on distinct, nonzero limiting inputs. |

## [SRG-EQUAL · SRG Amplitude Equality](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_AMPLITUDE_EQUALITY/publication/v0.1/manuscript/SRG_AMPLITUDE_EQUALITY_v0.1.tex)

srg · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [SRG-EQUAL-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_AMPLITUDE_EQUALITY/publication/v0.1/manuscript/SRG_AMPLITUDE_EQUALITY_v0.1.tex#L223) | Exact | Equal incoming amplitudes and equal frequencies remain equal at an all-active pass. | [`Splitting.active_equal`](TriOctagon/Splitting.lean#L53), [`Splitting.all_active`](TriOctagon/Splitting.lean#L62) Common frequencies, common input amplitude, all rows active. |
| [SRG-EQUAL-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_AMPLITUDE_EQUALITY/publication/v0.1/manuscript/SRG_AMPLITUDE_EQUALITY_v0.1.tex#L296) | Exact | Three particles are minimal for the common-frequency active/skip splitting mechanism; the actual two-band all-active mechanism is different. | [`Splitting.two_agree`](TriOctagon/Splitting.lean#L92), [`Splitting.singleton_agrees`](TriOctagon/Splitting.lean#L102), [`Splitting.three_positions`](TriOctagon/Splitting.lean#L113), [`Splitting.common_split`](TriOctagon/Splitting.lean#L143), [`Splitting.active_bands`](TriOctagon/Splitting.lean#L196), [`Splitting.both_enhanced`](TriOctagon/Splitting.lean#L251), [`Splitting.bands_split`](TriOctagon/Splitting.lean#L259), [`Splitting.source_splits`](TriOctagon/Splitting.lean#L323) Three-particle active/skip mechanism and a separate two-band all-active witness. |

## [SRG-GRID · SRG Signed-Grid Reachability](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_SIGNED_GRID_REACHABILITY/publication/v0.1/manuscript/SRG_SIGNED_GRID_REACHABILITY_v0.1.tex)

srg · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [SRG-GRID-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_SIGNED_GRID_REACHABILITY/publication/v0.1/manuscript/SRG_SIGNED_GRID_REACHABILITY_v0.1.tex#L142) | Exact | The uncompressed finite-grid map P is a global smooth bijection with smooth inverse. | [`GridInverse.residual_bound`](TriOctagon/GridInverse.lean#L87), [`GridInverse.lower_bound`](TriOctagon/GridInverse.lean#L102), [`GridInverse.bijective`](TriOctagon/GridInverse.lean#L124), [`GridInverse.smooth`](TriOctagon/GridInverse.lean#L131), [`GridInverse.smooth_inverse`](TriOctagon/GridInverse.lean#L170) Every positive finite periodic shape, before compression. |
| [SRG-GRID-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_SIGNED_GRID_REACHABILITY/publication/v0.1/manuscript/SRG_SIGNED_GRID_REACHABILITY_v0.1.tex#L245) | Exact | Second-pass signed floor access is equivalent to an exact range/preimage intersection criterion. | [`GridRange.first_range`](TriOctagon/GridRange.lean#L153), [`GridRange.capture_iff`](TriOctagon/GridRange.lean#L180), [`GridRange.access_iff`](TriOctagon/GridRange.lean#L189), [`GridRange.all_precursors`](TriOctagon/GridRange.lean#L200) Full intersection criterion and precursor union for positive finite grid sizes and gains. |
| [SRG-GRID-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_SIGNED_GRID_REACHABILITY/publication/v0.1/manuscript/SRG_SIGNED_GRID_REACHABILITY_v0.1.tex#L425) | Exact | Sharp small-grid thresholds distinguish singleton, same-sign and opposite-sign targets. | [`SignedGrid.singleton_iff`](TriOctagon/SignedGrid.lean#L216), [`SignedGrid.same_iff`](TriOctagon/SignedGrid.lean#L244), [`SignedGrid.opposite_iff`](TriOctagon/SignedGrid.lean#L283) Arbitrary positive gains on the specified grids. |

## [SRG-PRODUCT · SRG Multiplication Geometry and Mass-Shell Correspondence](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_MULTIPLICATION_MASS_SHELL/publication/v0.1/manuscript/SRG_MULTIPLICATION_MASS_SHELL_v0.1.tex)

srg · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [SRG-PRODUCT-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_MULTIPLICATION_MASS_SHELL/publication/v0.1/manuscript/SRG_MULTIPLICATION_MASS_SHELL_v0.1.tex#L155) | Exact | The positive product pair maps invertibly to a future-hyperbola pair (R,X) with R^2-X^2=ab. | [`MassShell.invariant`](TriOctagon/MassShell.lean#L18), [`MassShell.strict`](TriOctagon/MassShell.lean#L20), [`MassShell.split_bijection`](TriOctagon/MassShell.lean#L36) Positive factors at fixed strictly positive product. Future means positive first coordinate. |
| [SRG-PRODUCT-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_MULTIPLICATION_MASS_SHELL/publication/v0.1/manuscript/SRG_MULTIPLICATION_MASS_SHELL_v0.1.tex#L485) | Exact | Grouping four positive labelled factors into two has a two-dimensional invisible multiplicative kernel. | [`MassShell.action`](TriOctagon/MassShell.lean#L45), [`MassShell.acts_additively`](TriOctagon/MassShell.lean#L52), [`MassShell.onto`](TriOctagon/MassShell.lean#L57), [`MassShell.invisible`](TriOctagon/MassShell.lean#L60), [`MassShell.fibres`](TriOctagon/MassShell.lean#L72) Three factors grouped against the fourth, with a unique pair of real log parameters for each same-grouping partner. |
| [SRG-PRODUCT-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_MULTIPLICATION_MASS_SHELL/publication/v0.1/manuscript/SRG_MULTIPLICATION_MASS_SHELL_v0.1.tex#L510) | Exact | An adopted dimensional dictionary gives a positive collinear massive-shell correspondence. | [`MassShell.mass_identity`](TriOctagon/MassShell.lean#L102), [`MassShell.correspondence`](TriOctagon/MassShell.lean#L125), [`MassShell.boost`](TriOctagon/MassShell.lean#L129) Conditional dimensional dictionary with fixed positive K and c. No physical identification is inferred. |

## [SRG-DIGIT · SRG Contribution Geometry](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_CONTRIBUTION_GEOMETRY/publication/v0.1/manuscript/SRG_CONTRIBUTION_GEOMETRY_v0.1.tex)

srg · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [SRG-DIGIT-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_CONTRIBUTION_GEOMETRY/publication/v0.1/manuscript/SRG_CONTRIBUTION_GEOMETRY_v0.1.tex#L135) | Exact | Each fixed raw contribution becomes permanent once its required input digits are fixed. | [`Digits.permanent`](TriOctagon/Digits.lean#L36) Raw decimal convolution coefficient at any fixed depth, before carry propagation. |
| [SRG-DIGIT-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_CONTRIBUTION_GEOMETRY/publication/v0.1/manuscript/SRG_CONTRIBUTION_GEOMETRY_v0.1.tex#L312) | Exact | Adjacent positive contribution pairs obey a scale-plus-reciprocal action with telescoping log coordinate. | [`PairShift.scaled_boost`](TriOctagon/PairShift.lean#L61), [`PairShift.step`](TriOctagon/PairShift.lean#L68), [`PairShift.determinant`](TriOctagon/PairShift.lean#L74), [`PairShift.bilinear`](TriOctagon/PairShift.lean#L80), [`PairShift.telescoping`](TriOctagon/PairShift.lean#L104) Overlapping pairs of positive contributions. The multiplicative scale may vary. |
| [SRG-DIGIT-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_CONTRIBUTION_GEOMETRY/publication/v0.1/manuscript/SRG_CONTRIBUTION_GEOMETRY_v0.1.tex#L384) | Exact | The fixed raw product has unique largest contribution w3=0.508; positive canonical adjacent digits have imbalance at least 1/19. | [`DigitInputs.zeta_bounds`](TriOctagon/DigitInputs.lean#L72), [`DigitInputs.prefixes`](TriOctagon/DigitInputs.lean#L105), [`Digits.unique_max`](TriOctagon/Digits.lean#L103), [`Digits.canonical`](TriOctagon/Digits.lean#L118), [`Digits.anchor`](TriOctagon/Digits.lean#L130), [`Digits.reversal`](TriOctagon/Digits.lean#L151) Certified initial digits with an all-depth tail bound. The canonical digit comparison assumes both digits positive. |

## [SRG-RING · SRG Quantum Ring Spectral Correspondence](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_QUANTUM_RING_SPECTRAL_CORRESPONDENCE/publication/v0.1/SRG_QUANTUM_RING_v0.1.tex)

srg · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [SRG-RING-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_QUANTUM_RING_SPECTRAL_CORRESPONDENCE/publication/v0.1/SRG_QUANTUM_RING_v0.1.tex#L288) | Exact | The zero-excluded inverse-three-halves discrete Laplacian trace converges to L^3 zeta(3)/(4 pi^3), with explicit finite-size bounds. | [`RingEstimate.trace_spectrum`](TriOctagon/RingEstimate.lean#L205), [`RingEstimate.pairing`](TriOctagon/RingEstimate.lean#L109), [`RingEstimate.finite_error`](TriOctagon/RingEstimate.lean#L139), [`RingEstimate.limit`](TriOctagon/RingEstimate.lean#L181) From the displayed nonzero spectrum at exponent 3/2. Includes the even midpoint and a finite harmonic-number bound. |

## [SRG-ATTR · SRG Attractor Dynamics](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_ATTRACTOR_DYNAMICS/publication/v0.1/manuscript.tex)

srg · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [SRG-ATTR-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_ATTRACTOR_DYNAMICS/publication/v0.1/manuscript.tex#L129) | Exact | An exact inversion-paired nonempty selected mask has centroid zero; an empty mask has undefined centroid. | [`Masks.reflection`](TriOctagon/Masks.lean#L19), [`Masks.exact_centroid`](TriOctagon/Masks.lean#L22), [`Masks.zero_drive`](TriOctagon/Masks.lean#L45) Exact inversion pairing. An empty selection has no centroid. |
| [SRG-ATTR-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_ATTRACTOR_DYNAMICS/publication/v0.1/manuscript.tex#L204) | Exact | Each admitted exact-real fading-drive trajectory converges to a point on the attracting circle, with possible retained angular dependence on its entrance. | [`FadingLimit.endpoint`](TriOctagon/FadingLimit.lean#L92), [`FadingLimit.zero_drive_fixed`](TriOctagon/FadingLimit.lean#L121), [`FadingLimit.distinct_endpoints`](TriOctagon/FadingLimit.lean#L135) Exact-real fading drive with admissible first remap. Distinct limiting points already occur at zero drive. |
| [SRG-ATTR-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_ATTRACTOR_DYNAMICS/publication/v0.1/manuscript.tex#L466) | Pending | At alpha=1/32 the complete 800-update return map has the certified local attracting fixed point; indexed saved states enter its certified region. |  — |

## [VOL-I · SRG Simulation Reconstruction — Volume I](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_SIMULATION_RECONSTRUCTION_VOLUME_I/publication/v0.1.1/MANUSCRIPT/volume_i.tex)

srg · v0.1.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [VOL-I-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_SIMULATION_RECONSTRUCTION_VOLUME_I/publication/v0.1.1/MANUSCRIPT/sections/04_switching.tex#L247) | Exact | The reconstructed motion has an exact drive-damping bookkeeping identity on the specified sequential algorithm. | [`Motion.loss_nonneg`](TriOctagon/Motion.lean#L23), [`Motion.balance`](TriOctagon/Motion.lean#L43), [`Motion.post_toggle`](TriOctagon/Motion.lean#L54) Eight sequentially realized kicks and their compression losses, conditional on the realized displacements and post-toggle bits. |
| [VOL-I-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_SIMULATION_RECONSTRUCTION_VOLUME_I/publication/v0.1.1/MANUSCRIPT/sections/04_switching.tex#L287) | Exact | The unsigned-modulo displacement detector confounds seam crossings with motion; original callback frame labels may restart while state continues. | [`Motion.seam`](TriOctagon/Motion.lean#L64), [`Motion.negative_reading`](TriOctagon/Motion.lean#L68), [`Motion.false_alarm`](TriOctagon/Motion.lean#L75), [`Motion.missed_seam`](TriOctagon/Motion.lean#L81), [`Motion.repeated_zero`](TriOctagon/Motion.lean#L91) Exact detector counterexamples and a state-carrying fold for the supplied restarting labels. Callback chronology is documentary. |

## [VOL-II · SRG Simulation Reconstruction — Volume II](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_LOCAL_GEOMETRY_AND_RESONANCE_SIM04_SIM05/publication/v0.1.1/manuscript.tex)

srg · v0.1.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [VOL-II-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_LOCAL_GEOMETRY_AND_RESONANCE_SIM04_SIM05/publication/v0.1.1/manuscript.tex#L386) | Exact | An isolated component selecting five distinct non-self neighbors needs at least six points. | [`LocalMixing.minimum_six`](TriOctagon/LocalMixing.lean#L20), [`LocalMixing.six_complete`](TriOctagon/LocalMixing.lean#L27) Five distinct internal neighbors excluding self. A component of six forces the full non-self list. |
| [VOL-II-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_LOCAL_GEOMETRY_AND_RESONANCE_SIM04_SIM05/publication/v0.1.1/manuscript.tex#L394) | Exact | Under the stated positive unclipped assumptions, the normalized Seed Explorer amplitude interval cannot expand. | [`LocalMixing.normalize_step`](TriOctagon/LocalMixing.lean#L46), [`LocalMixing.within`](TriOctagon/LocalMixing.lean#L61), [`LocalMixing.seed_interval`](TriOctagon/LocalMixing.lean#L76) Positive unclipped normalized step with the stated weights. |
| [VOL-II-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_LOCAL_GEOMETRY_AND_RESONANCE_SIM04_SIM05/publication/v0.1.1/manuscript.tex#L417) | Exact | Infinity preserves exact within-group amplitude uniformity when the specified outgoing neighbor selections stay inside the group. | [`LocalMixing.infinity_uniform`](TriOctagon/LocalMixing.lean#L94) Exact uniform amplitudes on a group closed under the outgoing neighbor lists. |

## [VOL-III · SRG Simulation Reconstruction — Volume III](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_BAND_AND_LOCAL_FUSION_SIM06_SIM07/publication/v0.1-R1/manuscript.tex)

srg · v0.1-R1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [VOL-III-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_BAND_AND_LOCAL_FUSION_SIM06_SIM07/publication/v0.1-R1/manuscript.tex#L171) | Exact | Tower II uses band-wide fusion with its own staged operator and band logic. | [`Fusion.commute`](TriOctagon/Fusion.lean#L60), [`Fusion.untouched`](TriOctagon/Fusion.lean#L55), [`Fusion.band_delta`](TriOctagon/Fusion.lean#L72), [`Fusion.bridge`](TriOctagon/Fusion.lean#L86), [`Tower.tower_linear`](TriOctagon/Tower.lean#L97), [`Tower.guard_boundary`](TriOctagon/Tower.lean#L73), [`Tower.tower_stage`](TriOctagon/Tower.lean#L157) Tower II band-wide center and staged amplitude rule with incoming selections, labels, normalization data and noise supplied. |
| [VOL-III-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_BAND_AND_LOCAL_FUSION_SIM06_SIM07/publication/v0.1-R1/universe_sections.tex#L1) | Exact | Universe uses ordered local weighted centers; sequential writes alter what later points read. | [`Fusion.frontier`](TriOctagon/Fusion.lean#L125), [`Fusion.ordered_write`](TriOctagon/Fusion.lean#L131), [`Fusion.correction`](TriOctagon/Fusion.lean#L142), [`Fusion.reciprocal`](TriOctagon/Fusion.lean#L161), [`Fusion.locality`](TriOctagon/Fusion.lean#L170), [`Fusion.return_visible`](TriOctagon/Fusion.lean#L183), [`Tower.universe_linear`](TriOctagon/Tower.lean#L104), [`Tower.universe_stage`](TriOctagon/Tower.lean#L167) Ordered local centers and dependency on earlier writes. The selected graph, normalization data and draws are inputs. |
| [VOL-III-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_BAND_AND_LOCAL_FUSION_SIM06_SIM07/publication/v0.1-R1/closing_sections.tex#L68) | Pending | The volume closes its accepted SIM06/SIM07 reconstruction scopes while retaining finite-record limits, unrecovered original trajectories/runtime environments and the separate R3 and deferred-study qualifications. |  — |

## [EARLY-01 · Early SRG Recursive Motion: Stateful Feedback and Finite Replays](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/SIM01_SURVIVING_RECURSIVE_MOTION/publication/v0.1/SIM01_REPORT.md)

srg · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [EARLY-01-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/SIM01_SURVIVING_RECURSIVE_MOTION/publication/v0.1/SIM01_REPORT.md#L23) | Pending | The bounded source reconstruction distinguishes carried velocities/sign state from displayed tetrahedra, wrapping and clock modulation. |  — |

## [EARLY-02 · Repeated Driving and Retained State in Early SRG Motion](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/SIM02_REPEATED_DRIVE_AND_RETAINED_STATE/publication/v0.1/SRG_SIM02_REPEATED_DRIVING_AND_RETAINED_STATE_v0.1.tex)

srg · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [EARLY-02-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/SIM02_REPEATED_DRIVE_AND_RETAINED_STATE/publication/v0.1/SRG_SIM02_REPEATED_DRIVING_AND_RETAINED_STATE_v0.1.tex#L162) | Pending | Repeated driving renews speed pulses on the saved population without reproducing the tested same-phase labelled state. |  — |

## [EARLY-03 · Driving, Geometry, and Response Alignment](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/SIM03_DRIVING_GEOMETRY_AND_RESPONSE_ALIGNMENT/publication/v0.1/SRG_SIM03_DRIVING_GEOMETRY_AND_RESPONSE_ALIGNMENT_v0.1.tex)

srg · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [EARLY-03-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/SIM03_DRIVING_GEOMETRY_AND_RESPONSE_ALIGNMENT/publication/v0.1/SRG_SIM03_DRIVING_GEOMETRY_AND_RESPONSE_ALIGNMENT_v0.1.tex#L118) | Exact | The observed-path decomposition separates impulse magnitude, signed alignment and damping; saved scalar-variance reductions have a finite population scope. | [`SpeedAccount.square_balance`](TriOctagon/SpeedAccount.lean#L43), [`SpeedAccount.stable_loss`](TriOctagon/SpeedAccount.lean#L49), [`SpeedAccount.speed_balance`](TriOctagon/SpeedAccount.lean#L79), [`SpeedAccount.eight_centres`](TriOctagon/SpeedAccount.lean#L91), [`SpeedAccount.variance_identity`](TriOctagon/SpeedAccount.lean#L100) Realized path, signed alignment, damping and finite-population decomposition. Saved counts are empirical evidence. |

## [EARLY-04 · Finite-Step Collective-Speed Bounds I](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/SIM04_FINITE_STEP_COLLECTIVE_SPEED_BOUNDS/publication/v0.1/SRG_SIM04_COMPONENT_PROFILE_BOUNDS_v0.1.tex)

srg · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [EARLY-04-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/SIM04_FINITE_STEP_COLLECTIVE_SPEED_BOUNDS/publication/v0.1/SRG_SIM04_COMPONENT_PROFILE_BOUNDS_v0.1.tex#L78) | Exact | The component-profile hierarchy tightens finite-step bounds while retaining projection and cancellation slack. | [`Uncross.uncross`](TriOctagon/Uncross.lean#L32), [`SpeedProfile.component_bound`](TriOctagon/SpeedProfile.lean#L55), [`SpeedProfile.profile_bound`](TriOctagon/SpeedProfile.lean#L80), [`SpeedProfile.short_chain`](TriOctagon/SpeedProfile.lean#L107), [`SpeedChain.source_chain`](TriOctagon/SpeedChain.lean#L82) Complete component-profile chain including the weighted three-coordinate ordering and stated source bounds. |

## [EARLY-05 · Finite-Step Collective-Speed Bounds II](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/SIM05_SIGNED_RADIAL_CANCELLATION_BOUNDS/publication/v0.1/SRG_SIM05_SIGNED_RADIAL_INTERVALS_v0.1.tex)

srg · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [EARLY-05-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/SIM05_SIGNED_RADIAL_CANCELLATION_BOUNDS/publication/v0.1/SRG_SIM05_SIGNED_RADIAL_INTERVALS_v0.1.tex#L164) | Exact | Signed radial enclosures exploit collective cancellation and supply separate sufficient decrease/increase conditions. | [`Radial.numerator_bounds`](TriOctagon/Radial.lean#L82), [`SignedBands.cancellation`](TriOctagon/SignedBands.lean#L58), [`SignedBands.collective`](TriOctagon/SignedBands.lean#L65), [`SignedBands.refinement`](TriOctagon/SignedBands.lean#L75), [`SpeedEnvelope.radial_enclosure`](TriOctagon/SpeedEnvelope.lean#L113), [`SpeedEnvelope.centre_refines`](TriOctagon/SpeedEnvelope.lean#L144), [`SpeedEnvelope.block_enclosure`](TriOctagon/SpeedEnvelope.lean#L158), [`SpeedEnvelope.full_variance`](TriOctagon/SpeedEnvelope.lean#L164) Nested signed bounds for one and four segments. Population tests leave an overlap undecided. |

## [PAIR-I · Paired-Gap Geometry and Toroidal Observation Maps](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/PAIRED_GAP_GEOMETRY_OBSERVATION/publication/v0.1.1/manuscript.tex)

exchange · v0.1.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [PAIR-I-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/PAIRED_GAP_GEOMETRY_OBSERVATION/publication/v0.1.1/geometry.tex#L78) | Exact | The selected normal-crossing circle is unique within its specified family and meets exactly its paired finite measurement triangles. | [`PairedGap.median_unique`](TriOctagon/PairedGap.lean#L68), [`PairedGap.median_interior`](TriOctagon/PairedGap.lean#L112), [`PairedGap.crossings`](TriOctagon/PairedGap.lean#L128), [`PairedGap.patch_plane`](TriOctagon/PairedGap.lean#L270), [`PairedGap.crossing_tangent`](TriOctagon/PairedGap.lean#L195), [`PairedGap.transverse`](TriOctagon/PairedGap.lean#L281) Uniqueness in the prescribed median-plane family. Exactly the two paired finite triangles are crossed, with normal tangents. |
| [PAIR-I-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/PAIRED_GAP_GEOMETRY_OBSERVATION/publication/v0.1.1/geometry.tex#L106) | Exact | Each selected circle clears the filled shell and other selected circles; the six selected contacts are not coplanar. | [`PairedGap.seam_clearance`](TriOctagon/PairedGap.lean#L209), [`PairedGap.clear_surface`](TriOctagon/PairedGap.lean#L217), [`PairedGap.pairwise_clearance`](TriOctagon/PairedGap.lean#L250), [`PairedGap.plane_obstruction`](TriOctagon/PairedGap.lean#L236) Clearance from the filled shell and the other carrier circles. The six contacts cannot all lie in one plane. |
| [PAIR-I-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/PAIRED_GAP_GEOMETRY_OBSERVATION/publication/v0.1.1/observation.tex#L86) | Exact | The staged native observation has generic real rank four rather than six, with explicit exceptional strata. | [`StagedRank.scalar_recovery`](TriOctagon/StagedRank.lean#L304), [`StagedRank.differential`](TriOctagon/StagedRank.lean#L246), [`StagedRank.staged_rank`](TriOctagon/StagedRank.lean#L292), [`StagedRank.kernel_directions`](TriOctagon/StagedRank.lean#L334), [`StagedRank.exceptional`](TriOctagon/StagedRank.lean#L362), [`StagedRank.blind_all`](TriOctagon/StagedRank.lean#L378), [`StagedRank.origin_nondiff`](TriOctagon/StagedRank.lean#L316) Real derivative of the sufficient complete staged observation. Generic rank four and exceptional domains including the zero-input qualification. |

## [PAIR-II · Paired Driving and Exterior Identifiability](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/PAIRED_DRIVING_EXTERIOR_IDENTIFIABILITY/publication/v0.1/manuscript.tex)

exchange · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [PAIR-II-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/PAIRED_DRIVING_EXTERIOR_IDENTIFIABILITY/publication/v0.1/carrier.tex#L50) | Exact | The conditional periodic carrier has a signed local source-work/flux identity and finite-time energy bound. | [`CarrierWork.local_balance`](TriOctagon/CarrierWork.lean#L26), [`CarrierWork.periodic_parts`](TriOctagon/CarrierWork.lean#L39), [`CarrierWork.signed_work`](TriOctagon/CarrierWork.lean#L83), [`CarrierWork.integrated_work`](TriOctagon/CarrierWork.lean#L192), [`CarrierWork.finite_time`](TriOctagon/CarrierWork.lean#L208), [`CarrierWork.tent_integrals`](TriOctagon/CarrierWork.lean#L224), [`ArcTraces.periodic`](TriOctagon/ArcTraces.lean#L43), [`WeakWork.spatial`](TriOctagon/WeakWork.lean#L72), [`WeakWork.tested_ac`](TriOctagon/WeakWork.lean#L110), [`WeakWork.weak_derivative`](TriOctagon/WeakWork.lean#L148), [`WeakWork.distributional`](TriOctagon/WeakWork.lean#L172) Signed work, finite-time bounds and local weak formulation against time-dependent tests for the assumed carrier evolution. No claim of solution construction. |
| [PAIR-II-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/PAIRED_DRIVING_EXTERIOR_IDENTIFIABILITY/publication/v0.1/exterior.tex#L153) | Exact | Scalar exterior records can hide travelling direction; added height or calibrated directional data resolve only the stated ambiguities. | [`PairedSignals.plane`](TriOctagon/PairedSignals.lean#L81), [`PairedSignals.aliasing`](TriOctagon/PairedSignals.lean#L84), [`PairedSignals.power`](TriOctagon/PairedSignals.lean#L123), [`PairedSignals.two_rows`](TriOctagon/PairedSignals.lean#L90), [`PairedSignals.registered`](TriOctagon/PairedSignals.lean#L106), [`PairedSignals.calibrated`](TriOctagon/PairedSignals.lean#L111), [`AngularWindow.moments`](TriOctagon/AngularWindow.lean#L75), [`AngularWindow.scalar_nonzero`](TriOctagon/AngularWindow.lean#L108) Two-column phasor reduction, positive clearance and the stated sector hypotheses. Recovery needs nonparallel calibrated rows or directional channels. |
| [PAIR-II-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/PAIRED_DRIVING_EXTERIOR_IDENTIFIABILITY/publication/v0.1/timing.tex#L19) | Exact | Finite paired pulse histories have an exact temporal cross-phase criterion for directional bias. | [`PairedSignals.modulus`](TriOctagon/PairedSignals.lean#L28), [`PairedSignals.criterion`](TriOctagon/PairedSignals.lean#L34), [`PairedSignals.finite_pulses`](TriOctagon/PairedSignals.lean#L42), [`PairedSignals.real_histories`](TriOctagon/PairedSignals.lean#L58), [`PairedSignals.swap`](TriOctagon/PairedSignals.lean#L64), [`PairedSignals.common_time`](TriOctagon/PairedSignals.lean#L70) Exact per-mode cross-phase identity at every finite cutoff from the finite-history amplitude convention. No inference of nonzero net flux. |

## [TEMPORAL · Compact Temporal Encodings](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/COMPACT_TEMPORAL_ENCODINGS/publication/v0.1/manuscript.tex)

exchange · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [TEMPORAL-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/COMPACT_TEMPORAL_ENCODINGS/publication/v0.1/equivalence.tex#L5) | Exact | The five-real carrier representation is invertibly equivalent to ordinary port Fourier moments. | [`Moments.determinant`](TriOctagon/Moments.lean#L29), [`Moments.det_ne`](TriOctagon/Moments.lean#L36), [`Moments.decode_encode`](TriOctagon/Moments.lean#L44), [`Moments.encode_decode`](TriOctagon/Moments.lean#L50), [`Moments.same_information`](TriOctagon/Moments.lean#L58), [`Moments.five_real`](TriOctagon/Moments.lean#L75) Invertible carrier change of five real coordinates. The baseline information content is unchanged. |
| [TEMPORAL-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/COMPACT_TEMPORAL_ENCODINGS/publication/v0.1/equivalence.tex#L72) | Exact | An exact aggregate collision obstructs universal latest-order retrieval from the lossless aggregate. | [`Moments.pulse_shift`](TriOctagon/Moments.lean#L80), [`Moments.pulse_quarter`](TriOctagon/Moments.lean#L88), [`Moments.collision`](TriOctagon/Moments.lean#L110), [`Moments.no_latest_decoder`](TriOctagon/Moments.lean#L119) Two aligned quarter-lag histories agree in all five exact coordinates and in last completion time. |
| [TEMPORAL-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/COMPACT_TEMPORAL_ENCODINGS/publication/v0.1/failures.tex#L46) | Exact | At one-eighth-period lag the fixed 12-bit saturation map reverses every final label after the sufficient 67 pairs. | [`CellBounds.strict_cells`](TriOctagon/CellBounds.lean#L89), [`CellBounds.codes`](TriOctagon/CellBounds.lean#L112), [`Saturation.exact_blocks`](TriOctagon/Saturation.lean#L170), [`Saturation.all_labels`](TriOctagon/Saturation.lean#L43), [`Saturation.after_67`](TriOctagon/Saturation.lean#L68), [`Saturation.reversal`](TriOctagon/Saturation.lean#L81), [`Saturation.exact_threshold`](TriOctagon/Saturation.lean#L150) The paper gives 67 pairs as sufficient. A separate Lean refinement proves 64 is sharp over all incoming codes under the same 12-bit eighth-period event rule. |

## [SRG-BRIDGE · SRG Final Mathematical Bridge](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/FINAL_MATHEMATICAL_BRIDGE/publication/v0.1/SRG_FINAL_MATHEMATICAL_BRIDGE_v0.1.md)

srg · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [SRG-BRIDGE-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/FINAL_MATHEMATICAL_BRIDGE/publication/v0.1/SRG_FINAL_MATHEMATICAL_BRIDGE_v0.1.md#L86) | Exact | The adopted equal-channel area-norm preparation is uniquely the square-root lens gain times the supplied incident tensor state. | [`Bridge.balance_norm`](TriOctagon/Bridge.lean#L125), [`Bridge.preparation_power`](TriOctagon/Bridge.lean#L128), [`Bridge.unique_output`](TriOctagon/Bridge.lean#L135), [`Bridge.lens_output`](TriOctagon/Bridge.lean#L157) Area budget on squared norm with a common nonnegative amplitude. Zero incident input gives a unique output, not a unique gain. |
| [SRG-BRIDGE-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/FINAL_MATHEMATICAL_BRIDGE/publication/v0.1/SRG_FINAL_MATHEMATICAL_BRIDGE_v0.1.md#L113) | Exact | The fixed six-state transfer factors as B tensor A; its channel factor is a weighted three-cycle. | [`Bridge.primitive`](TriOctagon/Bridge.lean#L16), [`Bridge.core_actions`](TriOctagon/Bridge.lean#L40), [`Bridge.shift_actions`](TriOctagon/Bridge.lean#L49), [`Bridge.factor`](TriOctagon/Bridge.lean#L95), [`Bridge.normalized_cycle`](TriOctagon/Bridge.lean#L63), [`Bridge.expand`](TriOctagon/Bridge.lean#L70), [`Bridge.channel_cube`](TriOctagon/Bridge.lean#L79) Ordered factorization in helicity-major coordinates from the adopted channel and helicity factors. |
| [SRG-BRIDGE-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/FINAL_MATHEMATICAL_BRIDGE/publication/v0.1/SRG_FINAL_MATHEMATICAL_BRIDGE_v0.1.md#L133) | Exact | Eigenvector extraction intertwines the fixed six-state transfer with its reduced three-state transfer. | [`Helicity.fixed_reduction`](TriOctagon/Helicity.lean#L68), [`Bridge.right_inverse`](TriOctagon/Bridge.lean#L106), [`Bridge.injection`](TriOctagon/Bridge.lean#L109), [`Bridge.fixed_handoff`](TriOctagon/Bridge.lean#L165) Normalized eigenvector of the fixed helicity factor. Extraction intertwines the linear dynamics at every step. |

## [DRIFT · Cubic Common-Phase Drift on a Chiral Branch](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/MEASUREMENT_AND_CHIRAL_DRIFT/v0.1/drift/manuscript.tex)

response · v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [DRIFT-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/MEASUREMENT_AND_CHIRAL_DRIFT/v0.1/drift/manuscript.tex#L420) | Pending | The selected chiral relative-equilibrium branch has a cubic alternating leading common-phase drift; conjugation reverses its sign. |  — |

## [BRIDGE-I · First geometry-to-state bridge](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/top_to_recursive_bridge/TOP_TO_RECURSIVE_BRIDGE_DERIVATION.md)

geometry · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [BRIDGE-I-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/top_to_recursive_bridge/TOP_TO_RECURSIVE_BRIDGE_DERIVATION.md#L113) | Exact | For fixed oriented face planes, J_i(v)=n_i cross v squares to -I on the tangent plane, and the frame decoder is an isometry from C^3 to the direct sum of those planes, intertwining multiplication by i. | [`Origins.J_skew`](TriOctagon/Origins.lean#L83), [`Origins.J_square`](TriOctagon/Origins.lean#L87), [`Origins.bundle_isometry`](TriOctagon/Origins.lean#L109), [`Origins.bundle_intertwine`](TriOctagon/Origins.lean#L105) Oriented fixed tangent frames and the real norm of the three-coordinate complex input. |

## [BRIDGE-II · Phase Bridge II](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/phase_bridge_II/PHASE_BRIDGE_II_CODEX_REVIEW.md)

history · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [BRIDGE-II-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/phase_bridge_II/PHASE_BRIDGE_II_CODEX_REVIEW.md#L63) | Exact | Under the adopted isotropic Hamiltonian H=nu(q^2+p^2)/2 and convention i_X omega=dH with omega=dq wedge dp, the oscillator satisfies qdot=nu p, pdot=-nu q and Omegadot=-i nu Omega. | [`Hamiltonian.derivative`](TriOctagon/Hamiltonian.lean#L27), [`Hamiltonian.contraction`](TriOctagon/Hamiltonian.lean#L35), [`Hamiltonian.complex_rate`](TriOctagon/Hamiltonian.lean#L47), [`Hamiltonian.solution`](TriOctagon/Hamiltonian.lean#L54) The chosen isotropic H and contraction convention fix the minus sign. Includes the exponential solution. |

## [BRIDGE-III · Phase Bridge III corrected accepted synthesis](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/phase_bridge_III/PHASE_BRIDGE_III_ACCEPTED_RESULTS.md)

history · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [BRIDGE-III-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/phase_bridge_III/PHASE_BRIDGE_III_ACCEPTED_RESULTS.md#L9) | Exact | Away from zero, Omega=sqrt(2I) exp(i phi) gives dq wedge dp=dI wedge dphi. An action-dependent clock field is locally Hamiltonian in this fixed form exactly when its cross-partials agree. | [`Hamiltonian.polar`](TriOctagon/Hamiltonian.lean#L67), [`Hamiltonian.chart_derivative`](TriOctagon/Hamiltonian.lean#L78), [`Hamiltonian.area`](TriOctagon/Hamiltonian.lean#L89), [`Hamiltonian.partial_rate`](TriOctagon/Hamiltonian.lean#L106), [`Hamiltonian.symmetric`](TriOctagon/Hamiltonian.lean#L113), [`Hamiltonian.integrability`](TriOctagon/Hamiltonian.lean#L125) Positive actions for polar coordinates. On open convex charts, a differentiable clock one-form has a primitive iff the signed rate cross-partials agree. |

## [FACE · Folded-face state attachment](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/folded_face_state/FOLDED_FACE_STATE_ATTACHMENT_v0.1.md)

geometry · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [FACE-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/folded_face_state/FOLDED_FACE_STATE_ATTACHMENT_v0.1.md#L84) | Exact | The chosen face-state encoder E and decoder D satisfy ED=id on C^3, including zero, while DE is the tangent projector in ambient storage. This adopts the existing tangent isometry as the state attachment. | [`Transport.encode_decode`](TriOctagon/Transport.lean#L73), [`Transport.ambient_projection`](TriOctagon/Transport.lean#L88), [`Transport.decode_encode_iff`](TriOctagon/Transport.lean#L96) Per-slot coordinate inverse and tangent projection. |

## [CRYSTAL · Twisted-hex host registration](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/twisted_hex_crystal_registration_v0.1/CRYSTAL_HOST_REGISTRATION_REPORT.md)

geometry · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [CRYSTAL-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/twisted_hex_crystal_registration_v0.1/CRYSTAL_HOST_REGISTRATION_REPORT.md#L154) | Exact | Registering the upper triangle to the width-one host fixes its scale but leaves a lower degree of freedom. The additional lower-edge contact rule B_k=L_k-t J n_k gives alpha=r_0/sqrt(r_0^2+t^2)=cos(delta), delta=atan(t/r_0). | [`Registration.upper_parameters`](TriOctagon/Registration.lean#L18), [`Registration.upper_target`](TriOctagon/Registration.lean#L28), [`Registration.lower_target`](TriOctagon/Registration.lean#L34), [`Registration.lower_injective`](TriOctagon/Registration.lean#L59), [`Registration.lower_on_edge`](TriOctagon/Registration.lean#L48), [`Registration.alpha_cos`](TriOctagon/Registration.lean#L67), [`Registration.contraction`](TriOctagon/Registration.lean#L75), [`Registration.rebuild_upper`](TriOctagon/Registration.lean#L83) The width-one upper registration leaves a lower parameter. The cosine formula uses the additional lower-edge rule. |

## [CRYSTAL-FAMILY · Twisted-hex family analysis](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/twisted_hex_crystal_registration_v0.1/family_analysis/TWISTED_HEX_FAMILY_ANALYSIS.md)

geometry · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [CRYSTAL-FAMILY-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/twisted_hex_crystal_registration_v0.1/family_analysis/TWISTED_HEX_FAMILY_ANALYSIS.md#L45) | Exact | The signed static family has fixed upper registration and a rotated, dilated footprint; reflection exchanges its hands. At t=0 the vertex set has D3h symmetry, but each selected face complex retains D3 symmetry and the two face complexes do not merge. | [`CrystalGroup.upper_fixed`](TriOctagon/CrystalGroup.lean#L61), [`CrystalGroup.edge_registration`](TriOctagon/CrystalGroup.lean#L64), [`CrystalGroup.polar`](TriOctagon/CrystalGroup.lean#L54), [`CrystalGroup.signed_reflection`](TriOctagon/CrystalGroup.lean#L81), [`CrystalGroup.full_group`](TriOctagon/CrystalGroup.lean#L263), [`CrystalGroup.complex_group`](TriOctagon/CrystalGroup.lean#L342), [`CrystalGroup.group_sizes`](TriOctagon/CrystalGroup.lean#L351), [`CrystalGroup.different_complexes`](TriOctagon/CrystalGroup.lean#L333) The registered signed family, embedded vertex motions and the two finite face complexes. |

## [ATLAS · Current-kernel Mathematical Atlas completeness](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/completeness/v0.2/TRIOCTAGON_CURRENT_KERNEL_MATHEMATICAL_COMPLETENESS_REVIEW_v0.2.md)

software · v0.2

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [ATLAS-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/completeness/v0.2/TRIOCTAGON_CURRENT_KERNEL_MATHEMATICAL_COMPLETENESS_REVIEW_v0.2.md#L139) | Pending | The frozen current-kernel census accounts for all 75 declared rows at its v0.2 documentary checkpoint, including explicitly open-by-definition interfaces and separately qualified execution evidence. |  — |

## [KERNEL · Scientific kernel public contract](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/README.md)

software · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [KERNEL-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/README.md#L3) | Pending | The documented package 0.2.0/API 1.0.0 adds passive axial_snapshot and axial_source_budget observations, including the seven-term source account, without advancing or feeding back into native state. |  — |

## [ATLAS-01 · Complex triad documentary closeout](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_01_complex_triad/TRIOCTAGON_ATLAS_01_CLOSEOUT_v0.1.md)

software · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [ATLAS-01-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_01_complex_triad/TRIOCTAGON_ATLAS_01_CLOSEOUT_v0.1.md#L21) | Exact | The closeout identifies the C^3 state, L=-3Q and the ordered native map, and distinguishes recovered historical recurrence relatives from the later harmonic-three synchronizer. | [`Graph.lap_total`](TriOctagon/Graph.lean#L15), [`Native.deterministic_specialization`](TriOctagon/Native.lean#L47), [`Harmonics.ordered_native`](TriOctagon/Harmonics.lean#L47), [`Harmonics.historical_difference`](TriOctagon/Harmonics.lean#L36), [`Harmonics.amplitude_only`](TriOctagon/Harmonics.lean#L44) Mathematical distinctions between the supplied laws. Dates and provenance are documentary. |

## [ATLAS-02 · Cycle covering](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_02_cycle_covering/TRIOCTAGON_ATLAS_02_3_TO_12_COVERING_SOURCE_PACKET_v0.1.md)

software · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [ATLAS-02-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_02_cycle_covering/TRIOCTAGON_ATLAS_02_3_TO_12_COVERING_SOURCE_PACKET_v0.1.md#L189) | Exact | The unscaled residue pullback P intertwines the same-parameter native nonlinear map with its twelve-cycle lift. The normalized isometry Q=P/2 intertwines the linear Laplacian but not the same cubic map. | [`Cover.twelve`](TriOctagon/Cover.lean#L59), [`Cover.normalized_energy`](TriOctagon/Cover.lean#L203), [`Cover.normalized_lap`](TriOctagon/Cover.lean#L221), [`Cover.normalized_not_nonlinear`](TriOctagon/Cover.lean#L228) Unscaled nonlinear lift and normalized linear comparison. |

## [ATLAS-03 · Folded geometry](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_03_folded_geometry/TRIOCTAGON_ATLAS_03_FOLDED_GEOMETRY_SOURCE_PACKET_v0.1.md)

software · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [ATLAS-03-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_03_folded_geometry/TRIOCTAGON_ATLAS_03_FOLDED_GEOMETRY_SOURCE_PACKET_v0.1.md#L210) | Exact | The frozen folded module is an embedded oriented compact annulus after the source proves face intersections and vertex links; its two nine-edge rims are nonplanar. | [`Embedding.seam_iff`](TriOctagon/Embedding.lean#L138), [`Embedding.only_pairs`](TriOctagon/Embedding.lean#L153), [`Embedding.link_intervals`](TriOctagon/Embedding.lean#L213), [`Shell.opposite_seam_orientations`](TriOctagon/Shell.lean#L67), [`Annulus.rim_iff`](TriOctagon/Annulus.lean#L155), [`Embedding.nonplanar_rims`](TriOctagon/Embedding.lean#L180), [`Annulus.surface_compact`](TriOctagon/Annulus.lean#L148) Embedded annulus with matched seams, boundary links and two nonplanar rims. |

## [ATLAS-04 · Face state and chirality](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_04_face_state_chirality/TRIOCTAGON_ATLAS_04_FACE_STATE_CHIRALITY_SOURCE_PACKET_v0.1.md)

software · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [ATLAS-04-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_04_face_state_chirality/TRIOCTAGON_ATLAS_04_FACE_STATE_CHIRALITY_SOURCE_PACKET_v0.1.md#L69) | Exact | The decoder represents six real state coordinates as nine constrained ambient components. Its inverse holds on the tangent subspace, and multiplication by i is the oriented normal cross product there. | [`Attachment.dimensions`](TriOctagon/Attachment.lean#L111), [`Attachment.embed_read`](TriOctagon/Attachment.lean#L95), [`Attachment.quarter_turn`](TriOctagon/Attachment.lean#L40), [`Transport.ambient_projection`](TriOctagon/Transport.lean#L88) Tangent inverse and oriented multiplication by i. |

## [ATLAS-05 · Reference scaffold](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_05_reference_scaffold/TRIOCTAGON_ATLAS_05_REFERENCE_SCAFFOLD_SOURCE_PACKET_v0.1.md)

software · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [ATLAS-05-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_05_reference_scaffold/TRIOCTAGON_ATLAS_05_REFERENCE_SCAFFOLD_SOURCE_PACKET_v0.1.md#L135) | Exact | The scaffold gives an alternating convex equiangular hexagon; it is regular exactly when the geometric gap equals the segment length, equivalently p=sqrt(3)s/2. | [`Scaffold.recover`](TriOctagon/Scaffold.lean#L27), [`Scaffold.turns`](TriOctagon/Scaffold.lean#L45), [`Scaffold.equilateral_iff`](TriOctagon/Scaffold.lean#L54), [`Placement.strict_sides`](TriOctagon/Placement.lean#L17), [`Placement.supports_hull`](TriOctagon/Placement.lean#L37), [`Placement.support_eq`](TriOctagon/Placement.lean#L29) All six supporting lines, strict turns and the regularity criterion. |

## [ATLAS-06 · Z observer](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_06_z_observer/TRIOCTAGON_ATLAS_06_Z_OBSERVER_SOURCE_PACKET_v0.1.md)

software · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [ATLAS-06-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_06_z_observer/TRIOCTAGON_ATLAS_06_Z_OBSERVER_SOURCE_PACKET_v0.1.md#L342) | Exact | The ideal EMA m_next=0.99m+0.01 innovation preserves [-1,1] when state and innovation lie there; with constant innovation b its deviation from b scales as 0.99^n. Reading the EMA does not advance it. | [`Lens.ema_interval`](TriOctagon/Lens.lean#L132), [`Lens.ema_decay`](TriOctagon/Lens.lean#L142), [`Lens.memory_eq_ema`](TriOctagon/Lens.lean#L150), [`Envelope.pure_read`](TriOctagon/Envelope.lean#L83), [`Envelope.no_read_advance`](TriOctagon/Envelope.lean#L88) Repeated reads preserve the stored coordinate in the formal read model. |

## [ATLAS-07 · Diagnostics and display](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_07_diagnostics_and_display/TRIOCTAGON_ATLAS_07_DIAGNOSTICS_AND_DISPLAY_SOURCE_PACKET_v0.1.md)

software · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [ATLAS-07-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_07_diagnostics_and_display/TRIOCTAGON_ATLAS_07_DIAGNOSTICS_AND_DISPLAY_SOURCE_PACKET_v0.1.md#L246) | Exact | The exact finite native intensity increment is 2 epsilon sum(k_i s_i-s_i^2) - 2g sum_edges &#124;Omega_i-Omega_j&#124;^2 + &#124;&#124;D&#124;&#124;^2; the subsequent phase stage preserves moduli. | [`Readouts.intensity_budget`](TriOctagon/Readouts.lean#L259), [`Native.norm_step`](TriOctagon/Native.lean#L106) Full discrete increment and the modulus-preserving phase stage. |

## [ATLAS-08 · Boundary and fixed SRG handoff](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_08_boundary_srg_handoff/TRIOCTAGON_ATLAS_08_BOUNDARY_SRG_HANDOFF_SOURCE_PACKET_v0.1.md)

software · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [ATLAS-08-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_08_boundary_srg_handoff/TRIOCTAGON_ATLAS_08_BOUNDARY_SRG_HANDOFF_SOURCE_PACKET_v0.1.md#L293) | Exact | For the fixed SRG product U=B tensor A and a normalized eigenvector chi of the normal/unitary B, E_chi U^n=lambda_chi^n A^n E_chi on all C^6. A generic extraction bra has no such eigenvector reduction. | [`Helicity.helicity_unitary`](TriOctagon/Helicity.lean#L53), [`Helicity.fixed_reduction`](TriOctagon/Helicity.lean#L68), [`Helicity.necessary`](TriOctagon/Helicity.lean#L74), [`Helicity.generic_failure`](TriOctagon/Helicity.lean#L95) Named unitary product, arbitrary inputs, all steps and the first-axis obstruction for nonzero A. |

## [ATLAS-09 · Bounded operating region](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_09_bounded_operating_region/TRIOCTAGON_ATLAS_09_BOUNDED_OPERATING_REGION_SOURCE_PACKET_v0.1.md)

software · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [ATLAS-09-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_09_bounded_operating_region/TRIOCTAGON_ATLAS_09_BOUNDED_OPERATING_REGION_SOURCE_PACKET_v0.1.md#L67) | Exact | For the admitted triad, the sharp uniform one-step modulus bound is B=6/5+4*sqrt(15)/9&lt;3. The polydisc D_3 maps into D_B strictly inside D_3, hence is forward invariant at each fixed admitted configuration. | [`Bound.component`](TriOctagon/Bound.lean#L55), [`Bound.sharp`](TriOctagon/Bound.lean#L81), [`Bound.invariant`](TriOctagon/Bound.lean#L70) The specified deterministic profile only. |

## [ATLAS-A · General-cycle supplement](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/supplements/supplement_a_general_cycle_pullback/TRIOCTAGON_LANE1_SUPPLEMENT_A_GENERAL_CYCLE_PULLBACK_SOURCE_PACKET_v0.1.md)

software · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [ATLAS-A-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/supplements/supplement_a_general_cycle_pullback/TRIOCTAGON_LANE1_SUPPLEMENT_A_GENERAL_CYCLE_PULLBACK_SOURCE_PACKET_v0.1.md#L181) | Exact | For all positive M,d, the residue pullback obeys Delta_M P=P Delta_d exactly when d divides M. Its image is invariant exactly when d>M, d divides M, or (M,d)=(3,2). | [`Cover.intertwining_iff`](TriOctagon/Cover.lean#L97), [`Cover.all_invariant`](TriOctagon/Cover.lean#L189) Includes d larger than the ring. |

## [ATLAS-F · Transverse-theorem supplement](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/supplements/supplement_f_transverse_theorem_chain/TRIOCTAGON_LANE1_SUPPLEMENT_F_TRANSVERSE_THEOREM_CHAIN_SOURCE_PACKET_v0.1.md)

software · see source

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [ATLAS-F-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/supplements/supplement_f_transverse_theorem_chain/TRIOCTAGON_LANE1_SUPPLEMENT_F_TRANSVERSE_THEOREM_CHAIN_SOURCE_PACKET_v0.1.md#L9) | Pending | The supplement separates finite-step angular jets at lambda=0 from analytically justified limiting-angle statements, with a hypothesis ladder controlling gauge, contraction and nonresonance. |  — |

## [HS01 · Historical simulation 1: Three-point recursive attractor](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_SIMULATION_RECONSTRUCTION_VOLUME_I/publication/v0.1.1/MANUSCRIPT/sections/02_three_points.tex)

srg · v0.1.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| — | — | No linked claim in the portable atlas | — |

## [HS02 · Historical simulation 2: Eight-body tetrahedral display](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_SIMULATION_RECONSTRUCTION_VOLUME_I/publication/v0.1.1/MANUSCRIPT/sections/03_centroid.tex)

srg · v0.1.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| — | — | No linked claim in the portable atlas | — |

## [HS03 · Historical simulation 3: Switching eight-body dynamics](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_SIMULATION_RECONSTRUCTION_VOLUME_I/publication/v0.1.1/MANUSCRIPT/sections/04_switching.tex)

srg · v0.1.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| — | — | No linked claim in the portable atlas | — |

## [HS04 · Historical simulation 4: Seed Explorer](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_LOCAL_GEOMETRY_AND_RESONANCE_SIM04_SIM05/publication/v0.1.1/manuscript.tex)

srg · v0.1.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| — | — | No linked claim in the portable atlas | — |

## [HS05 · Historical simulation 5: Infinity](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_LOCAL_GEOMETRY_AND_RESONANCE_SIM04_SIM05/publication/v0.1.1/manuscript.tex)

srg · v0.1.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| — | — | No linked claim in the portable atlas | — |

## [HS06 · Historical simulation 6: Tower II](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_BAND_AND_LOCAL_FUSION_SIM06_SIM07/publication/v0.1-R1/manuscript.tex)

srg · v0.1-R1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| — | — | No linked claim in the portable atlas | — |

## [HS07 · Historical simulation 7: Universe](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_BAND_AND_LOCAL_FUSION_SIM06_SIM07/publication/v0.1-R1/universe_sections.tex)

srg · v0.1-R1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| — | — | No linked claim in the portable atlas | — |

## [GM01 · Gravity and magnetism: native constraints and explicit source dictionary](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM01/GRAVITY_AND_MAGNETISM.md)

conditional physical correspondence · accepted investigation; reviewed source as preserved in publication v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [GM01:INH-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/01_native.tex#L7) | Exact | Native recurrence and its regular-domain qualification | [`Graph.lap_total`](TriOctagon/Graph.lean#L15), [`Native.arg_origin`](TriOctagon/Native.lean#L51), [`Native.zero_iff`](TriOctagon/Native.lean#L109), [`Symmetry.step_rotate`](TriOctagon/Symmetry.lean#L40), [`Symmetry.zero_breaks_rotation`](TriOctagon/Symmetry.lean#L50) Inherited recurrence. Rotation uses a regular prestage. The zero convention admits a counterexample. |
| [GM01:INH-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/07_bounds.tex#L88) | Exact | Native potential and scoped full-map descent | [`Descent.descent`](TriOctagon/Descent.lean#L23), [`Descent.equality`](TriOctagon/Descent.lean#L32), [`Descent.fixed_circle`](TriOctagon/Descent.lean#L42), [`Work.native_potential_change`](TriOctagon/Work.lean#L156) Inherited internal potential and full-step decrease on the stated coherent domain at the specified tuple. |
| [GM01:INH-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/01_native.tex#L30) | Exact | Ambient axial attachment and restricted linear uniqueness | [`Equivariance.readouts`](TriOctagon/Equivariance.lean#L107), [`Equivariance.T_equivariant`](TriOctagon/Equivariance.lean#L164), [`Equivariance.unique_attachment`](TriOctagon/Equivariance.lean#L209), [`Equivariance.all_words`](TriOctagon/Equivariance.lean#L263) Inherited axial attachment for the declared action and linear class. |
| [GM01:INH-04](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM01/GRAVITY_AND_MAGNETISM.md#L27) | Pending | Response geometry, declared causal channels, and conditional SRG mass shell |  — |
| [GM01:DED-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/02_fields.tex#L1) | Exact | Underdetermination of extra mechanical updates with the same native projection | [`Work.projection`](TriOctagon/Work.lean#L22), [`Work.underdetermination`](TriOctagon/Work.lean#L29) Two different appended rules give identical native projections at every time. |
| [GM01:DED-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/01_native.tex#L34) | Exact | Sharp W versus total intensity relation | [`Readouts.axial_bound`](TriOctagon/Readouts.lean#L152), [`Readouts.sharp_example`](TriOctagon/Readouts.lean#L173) Sharp W bound in the adopted coordinates. |
| [GM01:DED-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/02_fields.tex#L73) | Exact | Intensity changes inside the accepted NPC finite domain | [`Readouts.intensity_drift`](TriOctagon/Readouts.lean#L277) Counterexample at the specified wells. |
| [GM01:DED-04](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM01/GRAVITY_AND_MAGNETISM.md#L1) | Exact | Naive localized axial B generally violates magnetic Gauss law | [`Work.gaussian_partial`](TriOctagon/Work.lean#L68), [`Work.localized_divergence`](TriOctagon/Work.lean#L80), [`Work.divergence_ne_zero`](TriOctagon/Work.lean#L88) Direct component derivatives of the naive Gaussian axial field. |
| [GM01:DED-05](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM01/GRAVITY_AND_MAGNETISM.md#L1) | Exact | Fixed graph coupling fails arbitrary independent-phase covariance | [`Work.graph_commutator`](TriOctagon/Work.lean#L39), [`Work.prestage_commutator`](TriOctagon/Work.lean#L45), [`Work.independent_phase_failure`](TriOctagon/Work.lean#L54) A one-site sign flip breaks covariance for nonzero fixed graph coupling. |
| [GM01:EXT-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/02_fields.tex#L7) | Pending | Body poses, smooth sources, m=m0+alpha I and moment=kappa R W |  — |
| [GM01:EXT-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/02_fields.tex#L23) | Pending | Newtonian Poisson equation, magnetostatics, passive/inertial mass equivalence and mechanical response |  — |
| [GM01:COND-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/02_fields.tex#L23) | Pending | Smooth source field solutions, currents, transverse projection and far fields |  — |
| [GM01:COND-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/02_fields.tex#L49) | Exact | Pair potential, forces, torques and fixed-source energy account | [`Forces.pair_energy`](TriOctagon/Forces.lean#L32), [`Forces.external_energy`](TriOctagon/Forces.lean#L38), [`Forces.dipole_force`](TriOctagon/Forces.lean#L101), [`Forces.torque`](TriOctagon/Forces.lean#L114), [`Forces.mechanical_rate`](TriOctagon/Forces.lean#L174), [`Forces.conserved`](TriOctagon/Forces.lean#L193), [`Decay.flux_zero`](TriOctagon/Decay.lean#L38), [`Decay.parts`](TriOctagon/Decay.lean#L79), [`FieldWork.gravity_variation`](TriOctagon/FieldWork.lean#L82), [`FieldWork.gravity_half`](TriOctagon/FieldWork.lean#L93), [`FieldWork.magnetic_variation`](TriOctagon/FieldWork.lean#L149), [`FieldWork.magnetic_half`](TriOctagon/FieldWork.lean#L168), [`FieldWork.remove_self`](TriOctagon/FieldWork.lean#L193) Admissible static fields and decaying tests, point approximation for cross terms. Fixed sources on collision-free paths. |
| [GM01:COND-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/02_fields.tex#L12) | Exact | Moment/mass bound, conjugation test, Fourier blind states and body-plane restriction | [`MomentLaw.moment_sq`](TriOctagon/MomentLaw.lean#L24), [`MomentLaw.refinement`](TriOctagon/MomentLaw.lean#L30), [`MomentLaw.magnitude_eq`](TriOctagon/MomentLaw.lean#L37), [`MomentLaw.plane`](TriOctagon/MomentLaw.lean#L41), [`MomentLaw.envelope`](TriOctagon/MomentLaw.lean#L50), [`MomentLaw.attained`](TriOctagon/MomentLaw.lean#L62), [`MomentLaw.reverse`](TriOctagon/MomentLaw.lean#L79), [`MomentLaw.blind`](TriOctagon/MomentLaw.lean#L103) Assumes the proposed mass and moment laws. The rotated body plane, conjugation sign, sharp bound and both Fourier blind families follow. |
| [GM01:DED-06](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/02_fields.tex#L73) | Exact | No state-only energy correction closes the specified fixed-position native split step for all separations | [`Work.real_witness`](TriOctagon/Work.lean#L98), [`Work.silent_start`](TriOctagon/Work.lean#L112), [`Work.real_mass`](TriOctagon/Work.lean#L119), [`Work.gravity_change`](TriOctagon/Work.lean#L129), [`Work.no_state_correction`](TriOctagon/Work.lean#L136) Identical real preparation at distinct positive separations, with the declared mass assignment. |
| [GM01:OPEN-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/06_observation.tex#L1) | Pending | Physical source selection, native backreaction, calibration, causality and empirical validation |  — |

## [GM02 · Fixed-center energy backreaction and bounded unique advance](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM02/GM02_DERIVATIONS.md)

conditional physical correspondence · accepted investigation; reviewed source as preserved in publication v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [GM02:GM02-P1](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/01_native.tex#L1) | Pending | Native map, GM01 mass/moment dictionary, and static pair potential |  — |
| [GM02:GM02-A1](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/03_feedback.tex#L21) | Pending | Quadratic stores, neutral initialization and frozen-direction feedback |  — |
| [GM02:GM02-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/01_native.tex#L58) | Exact | Magnetic silent-to-active work and angular obstruction | [`Magnetic.native_step`](TriOctagon/Magnetic.lean#L50), [`Magnetic.silent`](TriOctagon/Magnetic.lean#L62), [`Magnetic.exposed`](TriOctagon/Magnetic.lean#L69), [`Magnetic.orientations`](TriOctagon/Magnetic.lean#L93), [`Magnetic.angular_difference`](TriOctagon/Magnetic.lean#L123), [`Magnetic.no_common_correction`](TriOctagon/Magnetic.lean#L133) Specified Fourier preparation and two fixed orientations. |
| [GM02:GM02-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/02_fields.tex#L49) | Pending | Exact finite radial source cross energies |  — |
| [GM02:GM02-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/03_feedback.tex#L13) | Exact | Arithmetic endpoint fields give exact simultaneous work | [`Stores.simultaneous`](TriOctagon/Stores.lean#L32) Declared bilinear pair interaction and simultaneous changes. |
| [GM02:GM02-04](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/03_feedback.tex#L33) | Exact | Exact declared energy conservation and residual accounting | [`Stores.feedback_iff`](TriOctagon/Stores.lean#L59), [`Stores.path_work`](TriOctagon/Stores.lean#L104), [`Stores.energy_defect`](TriOctagon/Stores.lean#L128), [`Stores.conservation`](TriOctagon/Stores.lean#L138) Frozen directions and declared quadratic stores with the stated work law. |
| [GM02:GM02-05](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/03_feedback.tex#L1) | Exact | Neutral zero-load recovery and inability to move a native fixed state | [`Stores.neutral`](TriOctagon/Stores.lean#L84), [`Stores.nonneutral`](TriOctagon/Stores.lean#L90), [`Stores.immobile`](TriOctagon/Stores.lean#L93), [`Stores.zero_direction`](TriOctagon/Stores.lean#L100) Neutral initialization matters. Feedback cannot move a zero native increment. |
| [GM02:GM02-06](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/03_feedback.tex#L68) | Exact | Local existence and uniqueness on explicit boxes | [`GravityBox.unique_pair`](TriOctagon/GravityBox.lean#L74), [`FourierBox.native_path`](TriOctagon/FourierBox.lean#L37), [`FourierBox.normalized_pair`](TriOctagon/FourierBox.lean#L53), [`FourierBox.integrated`](TriOctagon/FourierBox.lean#L100), [`FourierBox.unit_direction`](TriOctagon/FourierBox.lean#L137), [`FourierBox.limits`](TriOctagon/FourierBox.lean#L143), [`FourierBox.straight_load`](TriOctagon/FourierBox.lean#L131), [`FourierBox.unique_pair`](TriOctagon/FourierBox.lean#L259), [`FourierBox.positive_range`](TriOctagon/FourierBox.lean#L280) Gravity and Fourier boxes under the stated normalized loads. This does not prove numerical solver convergence. |
| [GM02:GM02-07](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/04_spatial.tex#L5) | Exact | Equal-body branch, leading correction and exact response order | [`Ordering.equal_branch`](TriOctagon/Ordering.lean#L17), [`Ordering.first_order_work`](TriOctagon/Ordering.lean#L39), [`Ordering.gravity_leading`](TriOctagon/Ordering.lean#L54), [`Ordering.fourier_leading`](TriOctagon/Ordering.lean#L77), [`Ordering.gravity_order`](TriOctagon/Ordering.lean#L47), [`Ordering.angular_gap`](TriOctagon/Ordering.lean#L103), [`Ordering.response_order`](TriOctagon/Ordering.lean#L123) Equal-body fixed branches with explicit quadratic remainder bounds. Strict ordering in the specified matched load ranges. |
| [GM02:GM02-08](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/03_feedback.tex#L82) | Exact | Other roots outside the certified box | [`GravityBox.unique_pair`](TriOctagon/GravityBox.lean#L74), [`GravityBox.three_roots`](TriOctagon/GravityBox.lean#L96) Under the positive gravity load and stated bounds, the cubic has two other real roots outside the selected box. |
| [GM02:GM02-09](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/07_bounds.tex#L58) | Exact | Self, native and kinetic terms need their own work | [`Work.native_potential_change`](TriOctagon/Work.lean#L156), [`Stores.self_change`](TriOctagon/Stores.lean#L152), [`Stores.kinetic_change`](TriOctagon/Stores.lean#L158), [`Stores.extra_account`](TriOctagon/Stores.lean#L163) Self coefficients as assigned. Extra energy terms require separate accounting. |
| [GM02:GM02-O1](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/06_observation.tex#L1) | Pending | Source and storage calibration, physical carrier, clock, causal fields and motion |  — |

## [GM03 · Store identifiability, spatial response and switch-off test](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM03/GM03_DERIVATIONS.md)

conditional physical correspondence · accepted investigation; reviewed source as preserved in publication v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [GM03:GM03-P1](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/02_fields.tex#L1) | Pending | GM01 physical dictionary and GM02 fixed-center store feedback |  — |
| [GM03:GM03-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/04_spatial.tex#L62) | Exact | All-direction contraction coverage and neutral sign/locus | [`Spatial.contraction`](TriOctagon/Spatial.lean#L24), [`Spatial.coverage`](TriOctagon/Spatial.lean#L47), [`Spatial.scalar`](TriOctagon/Spatial.lean#L53), [`Spatial.sign`](TriOctagon/Spatial.lean#L60), [`Spatial.endpoint`](TriOctagon/Spatial.lean#L82), [`Spatial.locus`](TriOctagon/Spatial.lean#L94), [`Spatial.threshold`](TriOctagon/Spatial.lean#L107), [`Spatial.interior_angle`](TriOctagon/Spatial.lean#L125) All directions in the specified box with the fixed external branch data. Includes neutrality and the endpoint case. |
| [GM03:GM03-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/04_spatial.tex#L70) | Exact | Benchmark angle, critical distance and held-out doubled-distance response | [`Benchmark.values`](TriOctagon/Benchmark.lean#L33), [`Benchmark.unit`](TriOctagon/Benchmark.lean#L50), [`Benchmark.direction`](TriOctagon/Benchmark.lean#L60), [`Benchmark.allowed`](TriOctagon/Benchmark.lean#L82), [`Benchmark.exact_test`](TriOctagon/Benchmark.lean#L93), [`Benchmark.bracket`](TriOctagon/Benchmark.lean#L104), [`Benchmark.start_parallel`](TriOctagon/Benchmark.lean#L128), [`Benchmark.start_transverse`](TriOctagon/Benchmark.lean#L133), [`Benchmark.doubled_parallel`](TriOctagon/Benchmark.lean#L138), [`Benchmark.doubled_transverse`](TriOctagon/Benchmark.lean#L143) Exact critical angle and four loaded roots enclosed by signed rational brackets for the stated benchmark. |
| [GM03:GM03-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/05_test.tex#L6) | Exact | Matched-copy off-step doubling and persistent multiplier | [`Switch.persistent`](TriOctagon/Switch.lean#L20), [`Switch.sustained`](TriOctagon/Switch.lean#L25), [`Switch.doubling`](TriOctagon/Switch.lean#L35), [`Switch.matched`](TriOctagon/Switch.lean#L46), [`Switch.distinguish`](TriOctagon/Switch.lean#L59) Matched reached state. Doubling applies to the multiplier departure from unity. |
| [GM03:GM03-04](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/05_test.tex#L40) | Exact | Nonzero second native direction and regular prestages | [`Direction.factor`](TriOctagon/Direction.lean#L15), [`Direction.radii`](TriOctagon/Direction.lean#L20), [`Direction.radius`](TriOctagon/Direction.lean#L26), [`Direction.path_sum`](TriOctagon/Direction.lean#L36), [`Direction.coupling_small`](TriOctagon/Direction.lean#L45), [`Direction.coeff_bounds`](TriOctagon/Direction.lean#L60), [`Direction.second_pre`](TriOctagon/Direction.lean#L70), [`Direction.regular`](TriOctagon/Direction.lean#L76), [`Direction.component`](TriOctagon/Direction.lean#L92), [`Direction.direction_length`](TriOctagon/Direction.lean#L99) Nonzero next direction and regular prestages along the specified loaded Fourier segment. |
| [GM03:GM03-05](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/05_test.tex#L71) | Exact | External switching and geometry work | [`Switch.switch_work`](TriOctagon/Switch.lean#L69), [`Switch.geometry_work`](TriOctagon/Switch.lean#L74), [`Switch.simultaneous_work`](TriOctagon/Switch.lean#L82) External changes of switch, geometry or both at fixed source states. |
| [GM03:GM03-06](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/06_observation.tex#L7) | Exact | Registered advance projection and perpendicular-residual falsifier | [`Switch.perpendicular`](TriOctagon/Switch.lean#L95), [`Switch.recovered`](TriOctagon/Switch.lean#L99), [`Switch.residual_iff`](TriOctagon/Switch.lean#L103), [`Switch.error_bound`](TriOctagon/Switch.lean#L111) Registered real displacement with known nonzero native direction. |
| [GM03:GM03-07](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/06_observation.tex#L23) | Exact | Work-based scale estimate and loss of sensitivity near neutrality | [`Switch.scale_balance`](TriOctagon/Switch.lean#L122), [`Switch.scale_iff`](TriOctagon/Switch.lean#L130), [`Switch.neutral_independent`](TriOctagon/Switch.lean#L137), [`Switch.sensitivity`](TriOctagon/Switch.lean#L140) Loaded endpoint energy change and nonneutral denominator. Neutrality loses scale information. |
| [GM03:GM03-08](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/06_observation.tex#L46) | Exact | Two source/storage ratios and remaining scale/sign degeneracies | [`Switch.ratio_row`](TriOctagon/Switch.lean#L155), [`Switch.recover_ratios`](TriOctagon/Switch.lean#L161), [`Switch.signed_rank`](TriOctagon/Switch.lean#L167), [`Switch.common_scale`](TriOctagon/Switch.lean#L170), [`Benchmark.gravity_sign`](TriOctagon/Benchmark.lean#L148), [`Benchmark.identified`](TriOctagon/Benchmark.lean#L156) Zero baseline mass, two independent rows. Ratios leave a common scale and moment sign free. |
| [GM03:GM03-09](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/06_observation.tex#L1) | Pending | Existing observation and storage laws do not identify the complete proposed carrier |  — |
| [GM03:GM03-10](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/05_test.tex#L6) | Exact | Off-step matched-control mismatch rejects the feedback without refitting source scales | [`Switch.matched`](TriOctagon/Switch.lean#L46), [`Switch.rejects`](TriOctagon/Switch.lean#L53) A matched switch-off mismatch contradicts the stated feedback rule with identical reached native states. |
| [GM03:MR01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/05_test.tex#L55) | Exact | Middle-channel amplitude identifies first gain on specified path. | [`Direction.recover_middle`](TriOctagon/Direction.lean#L30) First multiplier from the middle amplitude on the admitted path. |
| [GM03:MR02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/05_test.tex#L63) | Exact | Nonzero registered B-component gives a necessary switch-off test. | [`Direction.middle_test`](TriOctagon/Direction.lean#L111) Necessary middle-channel test for the second update along the registered direction. |

## [GM04 · Prepared circular carrier, exterior curl and missing native coupling](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/evidence/GM06/inputs/GM05_reviewed/inputs/GM04_accepted/GM04_DERIVATIONS.md)

conditional physical correspondence · accepted investigation; reviewed source as preserved in publication v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [GM04:C04](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/02_field.tex#L1) | Pending | Exact curl, axial value, dipole tensor and uniform centered O(r^-5) remainder |  — |
| [GM04:C06](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/03_source.tex#L1) | Exact | Native W, ordered normal matrix and three distinct centers | [`Equivariance.readouts`](TriOctagon/Equivariance.lean#L107), [`Ports.rotated_axes`](TriOctagon/Ports.lean#L23), [`Ports.ordered`](TriOctagon/Ports.lean#L36), [`Ports.centre_injective`](TriOctagon/Ports.lean#L42) Positive width. The columns of T have circle order 2, 0, 1. |
| [GM04:C07](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/03_source.tex#L19) | Exact | Inherited carrier mean invariant and initially empty source obstruction | [`CarrierMean.translate`](TriOctagon/CarrierMean.lean#L15), [`CarrierMean.free`](TriOctagon/CarrierMean.lean#L20), [`CarrierMean.inherited`](TriOctagon/CarrierMean.lean#L32), [`CarrierMean.empty`](TriOctagon/CarrierMean.lean#L40), [`CarrierMean.circle`](TriOctagon/CarrierMean.lean#L46), [`CarrierMean.moment`](TriOctagon/CarrierMean.lean#L51) Periodic characteristic translations and a bounded mean on the inherited mild solution. An empty loop keeps zero centered moment. |
| [GM04:C08](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/03_source.tex#L30) | Exact | Old source-port ambiguity: exact equal-port states with opposite nonzero W | [`Ports.blind`](TriOctagon/Ports.lean#L99), [`Ports.no_decoder`](TriOctagon/Ports.lean#L122) At each yaw the two old ports coincide for conjugate inputs of intensity two with opposite nonzero W. |
| [GM04:C09](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/03_source.tex#L44) | Exact | Loaded WT mean and return-history qualification | [`CarrierMean.loaded_rate`](TriOctagon/CarrierMean.lean#L59), [`CarrierMean.history`](TriOctagon/CarrierMean.lean#L81), [`CarrierMean.roundtrip`](TriOctagon/CarrierMean.lean#L90), [`CarrierMean.startup`](TriOctagon/CarrierMean.lean#L97), [`CarrierMean.return_sensitive`](TriOctagon/CarrierMean.lean#L69) WT projected return in the co-moving equation and mild formula. Startup uses the empty-preparation return delay. |
| [GM04:C22](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/06_appendix.tex#L1) | Exact | Uniform differentiated-Newton-kernel bound | [`KernBound.positive`](TriOctagon/KernBound.lean#L17), [`KernBound.cauchy`](TriOctagon/KernBound.lean#L21), [`KernBound.transverse`](TriOctagon/KernBound.lean#L28), [`KernBound.diagonal`](TriOctagon/KernBound.lean#L74), [`KernBound.bilinear`](TriOctagon/KernBound.lean#L86), [`NewtonKernel.unit_sq`](TriOctagon/NewtonKernel.lean#L25), [`NewtonKernel.newton_rate`](TriOctagon/NewtonKernel.lean#L54), [`NewtonKernel.hessian_rate`](TriOctagon/NewtonKernel.lean#L58), [`NewtonKernel.first_rate`](TriOctagon/NewtonKernel.lean#L65), [`NewtonKernel.second_rate`](TriOctagon/NewtonKernel.lean#L74), [`NewtonKernel.bound`](TriOctagon/NewtonKernel.lean#L91), [`NewtonKernel.derivative_bound`](TriOctagon/NewtonKernel.lean#L102), [`NewtonKernel.first_bound`](TriOctagon/NewtonKernel.lean#L123) Differentiated Euclidean Newton Hessian in dual operator norm, via all unit projections away from zero. |

## [GM05 · Native-moment circulation impulse, initialization and signed work](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/evidence/GM06/inputs/order/GM05_DERIVATIONS_REVIEWED.md)

conditional physical correspondence · accepted investigation; reviewed source as preserved in publication v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [GM05:C10](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/03_source.tex#L52) | Exact | Full mean family and unique equal-weight minimum-storage lift | [`LoopLift.right`](TriOctagon/LoopLift.lean#L25), [`LoopLift.left`](TriOctagon/LoopLift.lean#L35), [`LoopLift.family`](TriOctagon/LoopLift.lean#L40), [`LoopLift.split`](TriOctagon/LoopLift.lean#L52), [`LoopLift.minimum`](TriOctagon/LoopLift.lean#L57) Planar target. The unique minimum assumes equal positive lengths and equal weights. |
| [GM05:C11](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/03_source.tex#L69) | Exact | Added mean impulse, persistent mismatch and interjump witness | [`LoopWork.uniform`](TriOctagon/LoopWork.lean#L19), [`LoopLift.mismatch`](TriOctagon/LoopLift.lean#L77), [`LoopLift.visible`](TriOctagon/LoopLift.lean#L82), [`LoopWork.interjump`](TriOctagon/LoopWork.lean#L77) A spatially uniform impulse preserves centered profiles and existing mismatch. The specified active RX port changes W between jumps. |
| [GM05:C12](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/03_source.tex#L99) | Exact | Exact native Fourier launch and opposite conjugate preparation | [`Magnetic.native_step`](TriOctagon/Magnetic.lean#L50), [`LoopLift.fourier`](TriOctagon/LoopLift.lean#L113), [`LoopLift.conjugate`](TriOctagon/LoopLift.lean#L126) Exact native Fourier step followed by the proposed uniform impulse from empty carriers. Conjugation negates the launch. |
| [GM05:C13](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/03_source.tex#L121) | Exact | Exact signed source work and empty-launch cost | [`LoopWork.signed`](TriOctagon/LoopWork.lean#L41), [`LoopWork.means`](TriOctagon/LoopWork.lean#L49), [`LoopWork.matched`](TriOctagon/LoopWork.lean#L54), [`LoopLift.launch_cost`](TriOctagon/LoopLift.lean#L139), [`LoopWork.signed_cost`](TriOctagon/LoopWork.lean#L66) Finite length and integrable first and second moments. Conjugates have equal launch cost. No donor assigned. |
| [GM05:C14](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/03_source.tex#L140) | Exact | Persistent common offset, reversal and changed-offset work | [`LoopLift.offset`](TriOctagon/LoopLift.lean#L86), [`LoopLift.reverse`](TriOctagon/LoopLift.lean#L92), [`LoopLift.changed_offset`](TriOctagon/LoopLift.lean#L103) An unchanged common offset survives source reversal. The energy difference for an imposed offset change includes a cross term. |
| [GM05:C21](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/05_scope.tex#L1) | Pending | Scope and missing source donor/autonomous receiving-state response |  — |

## [GM06 · Passive contour receiving, sampling and delay](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/evidence/GM06/GM06_DERIVATIONS_REVIEWED.md)

conditional physical correspondence · accepted investigation; reviewed source as preserved in publication v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| [GM06:C01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/01_coaxial.tex#L1) | Exact | Adopted delayed exterior vector observation and steady circle specialization | [`ProbePaths.arc_rate`](TriOctagon/ProbePaths.lean#L19), [`ProbePaths.unit_direction`](TriOctagon/ProbePaths.lean#L29), [`ProbePaths.steady`](TriOctagon/ProbePaths.lean#L43), [`ProbePaths.restore`](TriOctagon/ProbePaths.lean#L59) Delayed scalar and tangent observations specialize to the steady line integral in arclength. The straight delay and spatial kernel are adopted. |
| [GM06:C02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/01_coaxial.tex#L49) | Exact | Exact finite-radius coaxial sign, zero center vector and one-rim-sample corollary | [`Coaxial.geometry`](TriOctagon/Coaxial.lean#L22), [`Coaxial.clearance`](TriOctagon/Coaxial.lean#L29), [`Coaxial.pair`](TriOctagon/Coaxial.lean#L39), [`Coaxial.positive`](TriOctagon/Coaxial.lean#L49), [`Coaxial.sign`](TriOctagon/Coaxial.lean#L70), [`Coaxial.centre`](TriOctagon/Coaxial.lean#L87), [`Coaxial.rim`](TriOctagon/Coaxial.lean#L81) Aligned coaxial control only. Finite radii, positive gain, nonzero axial separation. Zero at the center and a signed tangent measurement on the rim. |
| [GM06:C03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/01_coaxial.tex#L89) | Exact | Actual radius and body-to-circle-center displacement | [`Ports.placement`](TriOctagon/Ports.lean#L55), [`Ports.centre_injective`](TriOctagon/Ports.lean#L42) Adopted radius, actual displaced centre and body translation at positive width. The coaxial test has a separate placement. |
| [GM06:C05](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/02_field.tex#L45) | Exact | Area-average readout and finite-radius averaging bounds | [`Green.radial_rate`](TriOctagon/Green.lean#L57), [`Green.angular_rate`](TriOctagon/Green.lean#L65), [`Green.turn`](TriOctagon/Green.lean#L74), [`Green.stokes`](TriOctagon/Green.lean#L84), [`DiskAverage.taylor`](TriOctagon/DiskAverage.lean#L45), [`DiskAverage.centered`](TriOctagon/DiskAverage.lean#L58), [`DiskAverage.row_bound`](TriOctagon/DiskAverage.lean#L78), [`DiskAverage.disk_bound`](TriOctagon/DiskAverage.lean#L98), [`DiskAverage.average_bound`](TriOctagon/DiskAverage.lean#L122), [`DiskSource.row_size`](TriOctagon/DiskSource.lean#L25), [`DiskSource.size`](TriOctagon/DiskSource.lean#L34), [`DiskSource.under`](TriOctagon/DiskSource.lean#L50), [`DiskSource.disk_rate`](TriOctagon/DiskSource.lean#L69), [`DiskSource.curve_size`](TriOctagon/DiskSource.lean#L117), [`DiskSource.disk_derivatives`](TriOctagon/DiskSource.lean#L125), [`DiskSource.disk_curvature`](TriOctagon/DiskSource.lean#L146), [`DiskBundle.center`](TriOctagon/DiskBundle.lean#L37), [`DiskBundle.tangent`](TriOctagon/DiskBundle.lean#L60), [`DiskBundle.field_bound`](TriOctagon/DiskBundle.lean#L83), [`DiskBundle.estimate`](TriOctagon/DiskBundle.lean#L90) Polar Stokes identity under regularity, centered averaging and finite-source error bound from the filled-disk representation with positive clearance. |
| [GM06:C15](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/04_receiver.tex#L1) | Exact | Registered finite native receiver with distinct source centers | [`Ports.centre_injective`](TriOctagon/Ports.lean#L42), [`Receiver.proper`](TriOctagon/Receiver.lean#L19), [`Receiver.registered`](TriOctagon/Receiver.lean#L24), [`Receiver.component`](TriOctagon/Receiver.lean#L44), [`LoopLift.fourier`](TriOctagon/LoopLift.lean#L113) Held launch, distinct source centers and the cyclically registered finite receiver. The body and circle centers differ. |
| [GM06:C16](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/04_receiver.tex#L36) | Exact | Native finite-area sign certificate for every R >= 100w | [`ReceiverBound.weight_eq`](TriOctagon/ReceiverBound.lean#L21), [`ReceiverBound.weight_ratio`](TriOctagon/ReceiverBound.lean#L27), [`ReceiverBound.shape`](TriOctagon/ReceiverBound.lean#L31), [`ReceiverBound.normalize`](TriOctagon/ReceiverBound.lean#L52), [`ReceiverBound.rational`](TriOctagon/ReceiverBound.lean#L64), [`ReceiverBound.positive`](TriOctagon/ReceiverBound.lean#L81), [`ReceiverBound.budget`](TriOctagon/ReceiverBound.lean#L86), [`ReceiverBound.sign`](TriOctagon/ReceiverBound.lean#L101), [`Translation.extend`](TriOctagon/Translation.lean#L19), [`Translation.shift`](TriOctagon/Translation.lean#L29), [`Translation.vertical`](TriOctagon/Translation.lean#L36), [`Translation.translated`](TriOctagon/Translation.lean#L39), [`Translation.centered`](TriOctagon/Translation.lean#L69), [`NativeDisk.units`](TriOctagon/NativeDisk.lean#L27), [`NativeDisk.axes`](TriOctagon/NativeDisk.lean#L29), [`NativeDisk.weight_sum`](TriOctagon/NativeDisk.lean#L34), [`NativeDisk.aggregate`](TriOctagon/NativeDisk.lean#L37), [`NativeDisk.axial`](TriOctagon/NativeDisk.lean#L42), [`NativeDisk.central_sum`](TriOctagon/NativeDisk.lean#L53), [`NativeDisk.distance`](TriOctagon/NativeDisk.lean#L66), [`NativeDisk.one`](TriOctagon/NativeDisk.lean#L72), [`NativeRim.speed`](TriOctagon/NativeRim.lean#L23), [`NativeRim.clearance`](TriOctagon/NativeRim.lean#L46), [`NativeRim.bundle`](TriOctagon/NativeRim.lean#L62), [`NativeRim.point_error`](TriOctagon/NativeRim.lean#L79), [`NativeRim.three_terms`](TriOctagon/NativeRim.lean#L96), [`NativeRim.reversal`](TriOctagon/NativeRim.lean#L110), [`NativeRim.measure`](TriOctagon/NativeRim.lean#L119), [`NativeRim.signed`](TriOctagon/NativeRim.lean#L141) Finite-area sign and reversal at R ≥ 100w derived with the actual launched weights, displaced centers, full disk clearance and stated regular Hessian field representation. |
| [GM06:C17](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/04_receiver.tex#L91) | Part | 1,024 exact contour samples resolve the sign at R=100w | [`Contour.periodic`](TriOctagon/Contour.lean#L24), [`Contour.quadrature`](TriOctagon/Contour.lean#L37), [`Contour.normalize`](TriOctagon/Contour.lean#L53), [`Contour.fraction`](TriOctagon/Contour.lean#L64), [`Contour.resolution`](TriOctagon/Contour.lean#L77), [`Contour.sample_sign`](TriOctagon/Contour.lean#L98), [`NativeRim.sampled`](TriOctagon/NativeRim.lean#L153) Continuous budget, periodic trapezoidal error and sign of the exact 1,024-term sum at R = 100w. The curvature estimate remains a premise. |
| [GM06:C18](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/04_receiver.tex#L115) | Exact | First arrival, complete static record and equal latest disk/rim delays | [`Receiver.upper`](TriOctagon/Receiver.lean#L56), [`Receiver.latest`](TriOctagon/Receiver.lean#L69), [`Receiver.early`](TriOctagon/Receiver.lean#L79), [`Receiver.plateau`](TriOctagon/Receiver.lean#L85), [`Receiver.bounds`](TriOctagon/Receiver.lean#L99) Straight delays with a held plateau and zero prehistory. The disk and rim share their latest delay. Strict waiting gives a neighborhood. |
| [GM06:C19](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/05_scope.tex#L6) | Exact | Measured scalar and body-local rank-two limitation | [`Ports.projector`](TriOctagon/Ports.lean#L73), [`Ports.same_samples`](TriOctagon/Ports.lean#L78), [`Ports.rotated_projector`](TriOctagon/Ports.lean#L88), [`Equivariance.rank_two`](TriOctagon/Equivariance.lean#L153), [`Ports.centre_injective`](TriOctagon/Ports.lean#L42) Scalar samples on one vector recover its body plane only. The three displaced loops need not sample the same vector. |
| [GM06:C20](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/05_scope.tex#L19) | Exact | Existing point probes and the two endpoint-closed WT paths | [`ProbePaths.restore`](TriOctagon/ProbePaths.lean#L59), [`ProbePaths.bearings`](TriOctagon/ProbePaths.lean#L69), [`ProbePaths.overlap`](TriOctagon/ProbePaths.lean#L96), [`ProbePaths.sites`](TriOctagon/ProbePaths.lean#L99), [`BrokenPaths.next`](TriOctagon/BrokenPaths.lean#L22), [`BrokenPaths.concatenate`](TriOctagon/BrokenPaths.lean#L24), [`BrokenPaths.endpoint`](TriOctagon/BrokenPaths.lean#L33), [`BrokenPaths.elbow_height`](TriOctagon/BrokenPaths.lean#L38), [`BrokenPaths.halfspace`](TriOctagon/BrokenPaths.lean#L56), [`BrokenPaths.separate`](TriOctagon/BrokenPaths.lean#L62), [`BrokenPaths.nonplanar`](TriOctagon/BrokenPaths.lean#L73) Frames, 84 distinct center sites, two disjoint closed six-edge WT routes and upper nonplanarity. Rim samples are separate. |
| [GM06:C23](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/02_field.tex#L70) | Pending | Numerical tables reproduce saved finite-radius controls |  — |
| [GM06:C24](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/06_appendix.tex#L19) | Pending | Provenance and evidence navigation |  — |

## [GM13 · Gravitational and magnetic source correspondence in the Tri-Octagon model: energy exchange and a switch-off test](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/main.tex)

conditional physical correspondence · publication v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| — | — | No linked claim in the portable atlas | — |

## [GM46 · Dipole Fields and Passive Loop Readout in the Tri-Octagon Model](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/main.tex)

conditional physical correspondence · publication v0.1

| Source | Status | Atlas statement | Proof and scope |
| --- | --- | --- | --- |
| — | — | No linked claim in the portable atlas | — |
