"""Build, audit, and reproduce the two checked-in navigation tables. Python 3.10+."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import quote

ROOT = Path(__file__).resolve().parent
PAPERS = ROOT.parent / "notebook/TriOcta_Lab/web/atlas-data.json"
PIN = "83a7c0f5e21e1314a7fcf542dafebd2556433ff7"
BASE = f"https://github.com/pzychozen/trioctagon-physics/blob/{PIN}/"

# Editorial links to precise mathematical statements. A link never promotes an
# entire source paper, proof technique, experiment or implementation to verified.
LINKS = {
    "A-01": ("Exact", "Cover.intertwining_iff Cover.all_invariant Cover.exception", "Positive sizes with both incidences counted."),
    "A-02": ("Exact", "Cover.pull_inj Cover.iterate_cover Cover.twelve", "The wells repeat with the input."),
    "B-01": ("Exact", "Attachment.read_embed Attachment.embed_read Attachment.transport_commutes Attachment.conjugacy Attachment.iterates", "Matched tangent representation and the transported step on all states."),
    "B-02": ("Exact", "Transport.signed_area Equivariance.transported_pair Equivariance.channel_swap Equivariance.all_words", "Signed transported area, label swaps and induced axial action."),
    "C-01": ("Exact", "Shell.counts Shell.two_simple_rims Annulus.cylinder_injective Annulus.cylinder_surjective Annulus.cylinder_continuous Annulus.surface_compact", "The annulus homeomorphism uses the actual filled panels."),
    "C-02": ("Exact", "ShellGroup.classification ShellGroup.symmetry_order ShellGroup.action_compose ShellGroup.vertex_symmetry_iff", "The twelve actions on the surface and the corresponding vertex-only characterization."),
    "D-01": ("Exact", "Scaffold.lengths Scaffold.turns Scaffold.regular_radius", "Equal sides in the supplied equiangular family."),
    "D-02": ("Exact", "Placement.rigid Placement.paperC Placement.endpoints Placement.host_gap", "Rigid registration, all six top endpoints and the unequal gap."),
    "E-01": ("Exact", "Lens.harmonic_shift Envelope.attained Envelope.default_miss", "Frozen nonzero amplitude and exact default lock 61/250."),
    "E-02": ("Exact", "Lens.chiral_slack Lens.chiral_bound Lens.chiral_equality", "Gram slack, upper bound and equality."),
    "E-03": ("Exact", "Lens.mirror_response Envelope.staged_limit Envelope.constant_limit Envelope.committed_limit Envelope.persistent_example", "Decay for the staged height and a nonzero limiting committed height."),
    "G-01": ("Exact", "Equivariance.reconstruct_all Equivariance.unique_attachment Equivariance.rank_two", "Recovery and uniqueness up to scale within the specified equivariant class."),
    "NRG-06": ("Exact", "Unfolding.fixed_background Response.characteristic_formula Unfolding.jordan Unfolding.unfolding Unfolding.conjugate_factors", "Linearized six-ring block. An explicit window on both sides of zero and Jordan coordinates at zero."),
    "NRG-07": ("Exact", "Coherence.autonomous Coherence.regular_autonomous ZeroStratum.gram_regular ZeroStratum.zero_exception", "Equal raw inputs can give different real and complex Gram entries at a zero prestage."),
    "RET-01": ("Exact", "Coherence.regular_return_iff Coherence.repeat_block Coherence.full_return_iff", "Conditional on regularity. Existence of a return is a separate question."),
    "SPHERE-01": ("Exact", "Meetings.exactly_three Meetings.radius_injective Meetings.distinct Meetings.event_counts Meetings.position_multiplicity", "Positive extension parameter in the normalized supporting-line family."),
    "INT-01": ("Exact", "Budget.component Budget.component_exchange Budget.total Readouts.intensity_budget", "Per-site mismatch and whole-step budget, with the quadratic remainder."),
    "SRG-GRID-02": ("Exact", "GridRange.first_range GridRange.capture_iff GridRange.access_iff GridRange.all_precursors", "Full intersection criterion and precursor union for positive finite grid sizes and gains."),
    "SRG-GRID-03": ("Exact", "SignedGrid.singleton_iff SignedGrid.same_iff SignedGrid.opposite_iff", "Arbitrary positive gains on the specified grids."),
    "FACE-01": ("Exact", "Transport.encode_decode Transport.ambient_projection Transport.decode_encode_iff", "Per-slot coordinate inverse and tangent projection."),
    "CRYSTAL-FAMILY-01": ("Exact", "CrystalGroup.upper_fixed CrystalGroup.edge_registration CrystalGroup.polar CrystalGroup.signed_reflection CrystalGroup.full_group CrystalGroup.complex_group CrystalGroup.group_sizes CrystalGroup.different_complexes", "The registered signed family, embedded vertex motions and the two finite face complexes."),
    "ATLAS-01-01": ("Exact", "Graph.lap_total Native.deterministic_specialization Harmonics.ordered_native Harmonics.historical_difference Harmonics.amplitude_only", "Mathematical distinctions between the supplied laws. Dates and provenance are documentary."),
    "ATLAS-02-01": ("Exact", "Cover.twelve Cover.normalized_energy Cover.normalized_lap Cover.normalized_not_nonlinear", "Unscaled nonlinear lift and normalized linear comparison."),
    "ATLAS-03-01": ("Exact", "Embedding.seam_iff Embedding.only_pairs Embedding.link_intervals Shell.opposite_seam_orientations Annulus.rim_iff Embedding.nonplanar_rims Annulus.surface_compact", "Embedded annulus with matched seams, boundary links and two nonplanar rims."),
    "ATLAS-04-01": ("Exact", "Attachment.dimensions Attachment.embed_read Attachment.quarter_turn Transport.ambient_projection", "Tangent inverse and oriented multiplication by i."),
    "ATLAS-05-01": ("Exact", "Scaffold.recover Scaffold.turns Scaffold.equilateral_iff Placement.strict_sides Placement.supports_hull Placement.support_eq", "All six supporting lines, strict turns and the regularity criterion."),
    "ATLAS-06-01": ("Exact", "Lens.ema_interval Lens.ema_decay Lens.memory_eq_ema Envelope.pure_read Envelope.no_read_advance", "Repeated reads preserve the stored coordinate in the formal read model."),
    "ATLAS-07-01": ("Exact", "Readouts.intensity_budget Native.norm_step", "Full discrete increment and the modulus-preserving phase stage."),
    "ATLAS-08-01": ("Exact", "Helicity.helicity_unitary Helicity.fixed_reduction Helicity.necessary Helicity.generic_failure", "Named unitary product, arbitrary inputs, all steps and the first-axis obstruction for nonzero A."),
    "ATLAS-09-01": ("Exact", "Bound.component Bound.sharp Bound.invariant", "The specified deterministic profile only."),
    "ATLAS-A-01": ("Exact", "Cover.intertwining_iff Cover.all_invariant", "Includes d larger than the ring."),
    "GM01:DED-02": ("Exact", "Readouts.axial_bound Readouts.sharp_example", "Sharp W bound in the adopted coordinates."),
    "GM01:DED-03": ("Exact", "Readouts.intensity_drift", "Counterexample at the specified wells."),
    "SRG-GRID-01": ("Exact", "GridInverse.residual_bound GridInverse.lower_bound GridInverse.bijective GridInverse.smooth GridInverse.smooth_inverse", "Every positive finite periodic shape, before compression."),
    "SPR-01": ("Exact", "PositiveRay.native_output PositiveRay.raw_inverse", "Signed values after one native update with specified settings and channel order."),
    "SPR-02": ("Exact", "PositiveRay.normalized_coherence PositiveRay.coherence_inverse PositiveRay.exceptional PositiveRay.coherence_identifies", "Fixed positive ray including a = 5."),
    "SPR-03": ("Exact", "PositiveRay.population_ambiguity", "The input strengths 2 and sqrt(382/85) give AB entries of opposite sign."),
    "SGO-01": ("Exact", "PositiveRay.output_intensity PositiveRay.intensity_difference PositiveRay.intensity_bijection PositiveRay.area_axial_zero", "Positive ray with the SPR settings. This is a one-dimensional inverse."),
    "SGO-02": ("Exact", "Snapshot.accounting Snapshot.record_iff Snapshot.sign_pair Snapshot.nonzero_pair Snapshot.phase_circle Snapshot.singleton", "Exact mathematical fields. The phase circle requires a nonzero state with zero complex bilinear square."),
    "MEASURE-01": ("Exact", "MeasureRay.derivative MeasureRay.gain_strict MeasureRay.equal_ratio MeasureRay.fixed_fibres MeasureRay.attainable", "Prescribed equal-radius lens gain on the closed ratio interval with fixed nonzero extraction."),
    "NRG-01": ("Exact", "Contraction.parseval Contraction.amplitude_modes Contraction.phase_modes Contraction.normal_test", "Homogeneous linear blocks on each nonempty finite ring. Phase excludes the constant mode."),
    "NRG-02": ("Exact", "Quotient.entry_from_stages Balance.cycle Balance.factorization Balance.positivity_at_reference Balance.local_balance", "Positive diagonal weights near a strictly stable equal triad. The explicit test also works with the stated off-diagonal signs."),
    "NRG-04": ("Exact", "Quotient.differences Quotient.quotient_poly Quotient.metric Quotient.nonnegative Quotient.repeated Quotient.roots Quotient.unbalanced", "Positive radii in the difference quotient. Diagonal balance can fail even with real roots."),
    "SRG-GEO-01": ("Exact", "Neighbors.distance_derivative Neighbors.normalized_derivative Neighbors.row_derivative", "Fixed selected list and differentiable positive distances. Includes the normalization derivative."),
    "SRG-GEO-02": ("Exact", "Neighbors.side_limit Neighbors.candidate_limit Neighbors.exchange_contrast Neighbors.exchange_jump Neighbors.no_jump", "One isolated exchange with prescribed limiting candidate terms, including the list enhancement."),
    "SRG-GEO-03": ("Exact", "Plateaus.log_branch Plateaus.continuous_nonzero Plateaus.same_plateau Plateaus.interior_difference Plateaus.jump_limit", "Signed compression on distinct, nonzero limiting inputs."),
    "SRG-EQUAL-01": ("Exact", "Splitting.active_equal Splitting.all_active", "Common frequencies, common input amplitude, all rows active."),
    "SRG-EQUAL-02": ("Exact", "Splitting.two_agree Splitting.singleton_agrees Splitting.three_positions Splitting.common_split Splitting.active_bands Splitting.both_enhanced Splitting.bands_split Splitting.source_splits", "Three-particle active/skip mechanism and a separate two-band all-active witness."),
    "NRG-03": ("Exact", "Metrics.from_coordinates Metrics.square_factor Metrics.to_symmetric Metrics.spectral_coordinates Metrics.criterion", "Arbitrary finite real square matrix, with a real invertible coordinate change. The metric can mix sites."),
    "PHASE-01": ("Exact", "Reconstruction.rep_props Reconstruction.next_invariant Reconstruction.lifted_update Arc.phase_inputs Arc.exact_history", "Every natural time with one initial bearing. The invariant interval is proved for the specified coefficients."),
    "PHASE-02": ("Exact", "Overlap.branch_resolved Arc.nested_arc Arc.exact_overlap Arc.exact_nonidentity", "Principal angles on the admitted arc, including a strict example at the fixed parameters."),
    "PHASE-03": ("Exact", "Bearings.same_line Bearings.affine_axes Bearings.decode_rotation Bearings.positioned_endpoint", "One stationary support per positioned panel with the prescribed frame signs."),
    "PHASE-04": ("Exact", "Bearings.tangent_gram Bearings.universal_rotation", "A single proper ambient rotation for every admitted state with fixed labels."),
    "SRG-PRODUCT-01": ("Exact", "MassShell.invariant MassShell.strict MassShell.split_bijection", "Positive factors at fixed strictly positive product. Future means positive first coordinate."),
    "SRG-PRODUCT-02": ("Exact", "MassShell.action MassShell.acts_additively MassShell.onto MassShell.invisible MassShell.fibres", "Three factors grouped against the fourth, with a unique pair of real log parameters for each same-grouping partner."),
    "SRG-PRODUCT-03": ("Exact", "MassShell.mass_identity MassShell.correspondence MassShell.boost", "Conditional dimensional dictionary with fixed positive K and c. No physical identification is inferred."),
    "GM01:DED-01": ("Exact", "Work.projection Work.underdetermination", "Two different appended rules give identical native projections at every time."),
    "GM01:DED-04": ("Exact", "Work.gaussian_partial Work.localized_divergence Work.divergence_ne_zero", "Direct component derivatives of the naive Gaussian axial field."),
    "GM01:DED-05": ("Exact", "Work.graph_commutator Work.prestage_commutator Work.independent_phase_failure", "A one-site sign flip breaks covariance for nonzero fixed graph coupling."),
    "GM01:DED-06": ("Exact", "Work.real_witness Work.silent_start Work.real_mass Work.gravity_change Work.no_state_correction", "Identical real preparation at distinct positive separations, with the declared mass assignment."),
    "GM02:GM02-01": ("Exact", "Magnetic.native_step Magnetic.silent Magnetic.exposed Magnetic.orientations Magnetic.angular_difference Magnetic.no_common_correction", "Specified Fourier preparation and two fixed orientations."),
    "GM02:GM02-03": ("Exact", "Stores.simultaneous", "Declared bilinear pair interaction and simultaneous changes."),
    "GM02:GM02-04": ("Exact", "Stores.feedback_iff Stores.path_work Stores.energy_defect Stores.conservation", "Frozen directions and declared quadratic stores with the stated work law."),
    "GM02:GM02-05": ("Exact", "Stores.neutral Stores.nonneutral Stores.immobile Stores.zero_direction", "Neutral initialization matters. Feedback cannot move a zero native increment."),
    "GM02:GM02-08": ("Exact", "GravityBox.unique_pair GravityBox.three_roots", "Under the positive gravity load and stated bounds, the cubic has two other real roots outside the selected box."),
    "GM02:GM02-09": ("Exact", "Work.native_potential_change Stores.self_change Stores.kinetic_change Stores.extra_account", "Self coefficients as assigned. Extra energy terms require separate accounting."),
    "SPHERE-02": ("Exact", "Rays.affine_position Rays.meeting_parameter Rays.event_on_every_ray Rays.later_iff Rays.first_last", "On each original outward ray, meetings with distinct supporting lines after the initial event."),
    "SRG-DIGIT-01": ("Exact", "Digits.permanent", "Raw decimal convolution coefficient at any fixed depth, before carry propagation."),
    "SRG-DIGIT-02": ("Exact", "PairShift.scaled_boost PairShift.step PairShift.determinant PairShift.bilinear PairShift.telescoping", "Overlapping pairs of positive contributions. The multiplicative scale may vary."),
    "SRG-DIGIT-03": ("Exact", "DigitInputs.zeta_bounds DigitInputs.prefixes Digits.unique_max Digits.canonical Digits.anchor Digits.reversal", "Certified initial digits with an all-depth tail bound. The canonical digit comparison assumes both digits positive."),
    "SCC-01": ("Exact", "Tilt.frames Tilt.literal_direction Tilt.norm_middle Tilt.obstruction Tilt.orthonormal_iff Tilt.gram_poly", "In the adopted orthonormal frame for either transverse angle. The tilt obstruction vanishes precisely when sin ε = 0."),
    "SCC-02": ("Exact", "Monomial.doubled Monomial.cubic_symmetry Monomial.entry_norm Monomial.monomial Monomial.coupled", "Phase off, nonzero onsite coefficient, with an additional common-phase and well-preserving restriction for nonzero graph coupling."),
    "TURN-02": ("Exact", "Delayed.affine Delayed.first_independent Delayed.square Delayed.onsite Delayed.second_mean", "Fixed entrance, wells and onsite coefficient with synchronization disabled. The three coefficients are exact."),
    "GM02:GM02-06": ("Exact", "GravityBox.unique_pair FourierBox.native_path FourierBox.normalized_pair FourierBox.integrated FourierBox.unit_direction FourierBox.limits FourierBox.straight_load FourierBox.unique_pair FourierBox.positive_range", "Gravity and Fourier boxes under the stated normalized loads. This does not prove numerical solver convergence."),
    "SRG-BRIDGE-01": ("Exact", "Bridge.balance_norm Bridge.preparation_power Bridge.unique_output Bridge.lens_output", "Area budget on squared norm with a common nonnegative amplitude. Zero incident input gives a unique output, not a unique gain."),
    "SRG-BRIDGE-02": ("Exact", "Bridge.primitive Bridge.core_actions Bridge.shift_actions Bridge.factor Bridge.normalized_cycle Bridge.expand Bridge.channel_cube", "Ordered factorization in helicity-major coordinates from the adopted channel and helicity factors."),
    "SRG-BRIDGE-03": ("Exact", "Helicity.fixed_reduction Bridge.right_inverse Bridge.injection Bridge.fixed_handoff", "Normalized eigenvector of the fixed helicity factor. Extraction intertwines the linear dynamics at every step."),
    "LENS-01": ("Exact", "CircleLens.J_increasing CircleLens.joint_inverse CircleLens.rigid_placement", "For positive radius and positive half-angle up to coincidence. Starts at the perimeter and area formulas."),
    "LENS-02": ("Exact", "CircleLens.tangent_data CircleLens.coincident_data CircleLens.jacobian_identity CircleLens.jacobian_positive CircleLens.endpoint_jacobians CircleLens.tangent_condition CircleLens.coincidence_condition", "Distinct one-sided limits of relative angle sensitivity. Coincidence remains identifiable."),
    "RECIRC-01": ("Exact", "Recirc.one_turn Recirc.recur Recirc.fields_recur Recirc.stocks", "Periodic translated characteristic profiles during a source-off interval."),
    "RECIRC-02": ("Exact", "Recirc.cut_plus Recirc.cut_minus Recirc.throughput Recirc.field_throughput Recirc.repeated", "Oriented and gross cut integrals for the declared continuous representatives."),
    "RECIRC-03": ("Exact", "Recirc.return_ratio Recirc.deficit_split Recirc.two_ledgers", "Two admissible ledgers with identical return deficit and different diversion."),
    "NPC-03": ("Exact", "RetainedImage.joint_span NPC.recover_keep NPC.advance_keep NPC.retained_closed NPC.all_steps", "Three intensities and two signed areas at the fixed tuple. The joint arcsine span characterizes the admitted image."),
    "NPC-04": ("Exact", "NPC.matched NPC.trace_formula NPC.retention", "At each admitted state, including all matched edge energies."),
    "NPC-05": ("Exact", "RealClosure.real_fibres RealClosure.real_closed RealClosure.real_energy Dictionary.single_fails Dictionary.signed_minimum Dictionary.real_minimum", "Raw off-diagonal component dictionary with the three intensities already known."),
    "NPC-02": ("Exact", "PreDescent.pre_decrease SyncEdges.sync_edge Descent.sync_potential Descent.descent Aligned.minimum_angle Profile.unique_profile Descent.equality Descent.fixed_circle", "At the specified tuple on the closed coherent domain. Exact decrease bound on the squared prestage increment. Equality precisely on the aligned fixed circle."),
    "TURN-03": ("Exact", "Arc.phase_invariant Profile.unique_profile NestedLimit.bearing_arc Increments.increments Residual.residual_limit Comparison.comparison Relaxation.radial_limit Relaxation.relaxation", "Specified cube and coherent arc at the fixed coefficients. The limiting phase can depend on the entrance."),
    "TEMPORAL-01": ("Exact", "Moments.determinant Moments.det_ne Moments.decode_encode Moments.encode_decode Moments.same_information Moments.five_real", "Invertible carrier change of five real coordinates. The baseline information content is unchanged."),
    "TEMPORAL-02": ("Exact", "Moments.pulse_shift Moments.pulse_quarter Moments.collision Moments.no_latest_decoder", "Two aligned quarter-lag histories agree in all five exact coordinates and in last completion time."),
    "TEMPORAL-03": ("Exact", "CellBounds.strict_cells CellBounds.codes Saturation.exact_blocks Saturation.all_labels Saturation.after_67 Saturation.reversal Saturation.exact_threshold", "The paper gives 67 pairs as sufficient. A separate Lean refinement proves 64 is sharp over all incoming codes under the same 12-bit eighth-period event rule."),
    "GM01:INH-01": ("Exact", "Graph.lap_total Native.arg_origin Native.zero_iff Symmetry.step_rotate Symmetry.zero_breaks_rotation", "Inherited recurrence. Rotation uses a regular prestage. The zero convention admits a counterexample."),
    "GM01:INH-02": ("Exact", "Descent.descent Descent.equality Descent.fixed_circle Work.native_potential_change", "Inherited internal potential and full-step decrease on the stated coherent domain at the specified tuple."),
    "GM01:INH-03": ("Exact", "Equivariance.readouts Equivariance.T_equivariant Equivariance.unique_attachment Equivariance.all_words", "Inherited axial attachment for the declared action and linear class."),
    "GM04:C06": ("Exact", "Equivariance.readouts Ports.rotated_axes Ports.ordered Ports.centre_injective", "Positive width. The columns of T have circle order 2, 0, 1."),
    "GM04:C08": ("Exact", "Ports.blind Ports.no_decoder", "At each yaw the two old ports coincide for conjugate inputs of intensity two with opposite nonzero W."),
    "GM05:C10": ("Exact", "LoopLift.right LoopLift.left LoopLift.family LoopLift.split LoopLift.minimum", "Planar target. The unique minimum assumes equal positive lengths and equal weights."),
    "GM05:C12": ("Exact", "Magnetic.native_step LoopLift.fourier LoopLift.conjugate", "Exact native Fourier step followed by the proposed uniform impulse from empty carriers. Conjugation negates the launch."),
    "GM05:C14": ("Exact", "LoopLift.offset LoopLift.reverse LoopLift.changed_offset", "An unchanged common offset survives source reversal. The energy difference for an imposed offset change includes a cross term."),
    "GM06:C03": ("Exact", "Ports.placement Ports.centre_injective", "Adopted radius, actual displaced centre and body translation at positive width. The coaxial test has a separate placement."),
    "GM06:C19": ("Exact", "Ports.projector Ports.same_samples Ports.rotated_projector Equivariance.rank_two Ports.centre_injective", "Scalar samples on one vector recover its body plane only. The three displaced loops need not sample the same vector."),
    "SRG-I-01": ("Exact", "Foundation.roots Foundation.missing Foundation.continuum Foundation.unique", "All real branches of the implicit successor. Includes the positive threshold cases with absent or nonunique successors."),
    "SRG-I-02": ("Exact", "Foundation.exchange Foundation.quarter_turn Foundation.printed_operators", "Fixed linear substage. The quarter turn also requires the cross block to vanish."),
    "VOL-I-01": ("Exact", "Motion.loss_nonneg Motion.balance Motion.post_toggle", "Eight sequentially realized kicks and their compression losses, conditional on the realized displacements and post-toggle bits."),
    "VOL-I-02": ("Exact", "Motion.seam Motion.negative_reading Motion.false_alarm Motion.missed_seam Motion.repeated_zero", "Exact detector counterexamples and a state-carrying fold for the supplied restarting labels. Callback chronology is documentary."),
    "VOL-II-01": ("Exact", "LocalMixing.minimum_six LocalMixing.six_complete", "Five distinct internal neighbors excluding self. A component of six forces the full non-self list."),
    "VOL-II-02": ("Exact", "LocalMixing.normalize_step LocalMixing.within LocalMixing.seed_interval", "Positive unclipped normalized step with the stated weights."),
    "VOL-II-03": ("Exact", "LocalMixing.infinity_uniform", "Exact uniform amplitudes on a group closed under the outgoing neighbor lists."),
    "SRG-ATTR-01": ("Exact", "Masks.reflection Masks.exact_centroid Masks.zero_drive", "Exact inversion pairing. An empty selection has no centroid."),
    "SRG-RING-01": ("Exact", "RingEstimate.trace_spectrum RingEstimate.pairing RingEstimate.finite_error RingEstimate.limit", "From the displayed nonzero spectrum at exponent 3/2. Includes the even midpoint and a finite harmonic-number bound."),
    "GM03:GM03-01": ("Exact", "Spatial.contraction Spatial.coverage Spatial.scalar Spatial.sign Spatial.endpoint Spatial.locus Spatial.threshold Spatial.interior_angle", "All directions in the specified box with the fixed external branch data. Includes neutrality and the endpoint case."),
    "GM03:GM03-02": ("Exact", "Benchmark.values Benchmark.unit Benchmark.direction Benchmark.allowed Benchmark.exact_test Benchmark.bracket Benchmark.start_parallel Benchmark.start_transverse Benchmark.doubled_parallel Benchmark.doubled_transverse", "Exact critical angle and four loaded roots enclosed by signed rational brackets for the stated benchmark."),
    "GM03:GM03-03": ("Exact", "Switch.persistent Switch.sustained Switch.doubling Switch.matched Switch.distinguish", "Matched reached state. Doubling applies to the multiplier departure from unity."),
    "GM03:GM03-04": ("Exact", "Direction.factor Direction.radii Direction.radius Direction.path_sum Direction.coupling_small Direction.coeff_bounds Direction.second_pre Direction.regular Direction.component Direction.direction_length", "Nonzero next direction and regular prestages along the specified loaded Fourier segment."),
    "GM03:GM03-05": ("Exact", "Switch.switch_work Switch.geometry_work Switch.simultaneous_work", "External changes of switch, geometry or both at fixed source states."),
    "GM03:GM03-06": ("Exact", "Switch.perpendicular Switch.recovered Switch.residual_iff Switch.error_bound", "Registered real displacement with known nonzero native direction."),
    "GM03:GM03-07": ("Exact", "Switch.scale_balance Switch.scale_iff Switch.neutral_independent Switch.sensitivity", "Loaded endpoint energy change and nonneutral denominator. Neutrality loses scale information."),
    "GM03:GM03-08": ("Exact", "Switch.ratio_row Switch.recover_ratios Switch.signed_rank Switch.common_scale Benchmark.gravity_sign Benchmark.identified", "Zero baseline mass, two independent rows. Ratios leave a common scale and moment sign free."),
    "GM03:GM03-10": ("Exact", "Switch.matched Switch.rejects", "A matched switch-off mismatch contradicts the stated feedback rule with identical reached native states."),
    "GM03:MR01": ("Exact", "Direction.recover_middle", "First multiplier from the middle amplitude on the admitted path."),
    "GM03:MR02": ("Exact", "Direction.middle_test", "Necessary middle-channel test for the second update along the registered direction."),
    "ORIG-02": ("Exact", "Origins.octagon_bound Origins.centered_radius Origins.radius_expression Origins.centered_encloses Origins.enclosure_bound Origins.unique_enclosure", "Filled faces at positive width. Balanced seam endpoints bound every ball and force the center in the equality case."),
    "ORIG-03": ("Exact", "Origins.crossing_units", "Whole A chord versus the unit-width addition at each end in B."),
    "BRIDGE-I-01": ("Exact", "Origins.J_skew Origins.J_square Origins.bundle_isometry Origins.bundle_intertwine", "Oriented fixed tangent frames and the real norm of the three-coordinate complex input."),
    "CRYSTAL-01": ("Exact", "Registration.upper_parameters Registration.upper_target Registration.lower_target Registration.lower_injective Registration.lower_on_edge Registration.alpha_cos Registration.contraction Registration.rebuild_upper", "The width-one upper registration leaves a lower parameter. The cosine formula uses the additional lower-edge rule."),
    "TOROID-01": ("Exact", "Toroid.intersection_iff Toroid.horn_intersection Toroid.spindle_margin Toroid.spindle_containment Toroid.image_in_body Toroid.negative_sheet", "Full chart images including both signed meridians. The spindle body has a separate containment criterion."),
    "TOROID-02": ("Exact", "ToroidSamples.intensity ToroidSamples.special_recovery ToroidSamples.determinant_identity ToroidSamples.known_phase ToroidSamples.injective_iff ToroidSamples.distinct_mod_pi", "Recovery of three intensity coefficients for phases distinct modulo pi. No uniqueness of the complex amplitude pair."),
    "TOROID-03": ("Exact", "ToroidRigid.exp_distinct ToroidRigid.dominant ToroidRigid.flat_intensity ToroidRigid.rigid_constant ToroidRigid.rigid_zero", "Rigid rotation over an interval under the finite Gaussian ring family hypotheses."),
    "SRG-ATTR-02": ("Exact", "FadingLimit.endpoint FadingLimit.zero_drive_fixed FadingLimit.distinct_endpoints", "Exact-real fading drive with admissible first remap. Distinct limiting points already occur at zero drive."),
    "GM05:C11": ("Exact", "LoopWork.uniform LoopLift.mismatch LoopLift.visible LoopWork.interjump", "A spatially uniform impulse preserves centered profiles and existing mismatch. The specified active RX port changes W between jumps."),
    "GM05:C13": ("Exact", "LoopWork.signed LoopWork.means LoopWork.matched LoopLift.launch_cost LoopWork.signed_cost", "Finite length and integrable first and second moments. Conjugates have equal launch cost. No donor assigned."),
    "GM04:C07": ("Exact", "CarrierMean.translate CarrierMean.free CarrierMean.inherited CarrierMean.empty CarrierMean.circle CarrierMean.moment", "Periodic characteristic translations and a bounded mean on the inherited mild solution. An empty loop keeps zero centered moment."),
    "GM04:C09": ("Exact", "CarrierMean.loaded_rate CarrierMean.history CarrierMean.roundtrip CarrierMean.startup CarrierMean.return_sensitive", "WT projected return in the co-moving equation and mild formula. Startup uses the empty-preparation return delay."),
    "RX-02": ("Exact", "Capacity.bilinear Capacity.floor_bound Capacity.ceiling", "For all times of a global native exchange solution in the frame ending in the kernel axis. Ceiling on net native extraction."),
    "CAP-01": ("Exact", "Capacity.real_form Capacity.projection Capacity.ceiling", "Conservation of the signed Hermitian form in the fixed kernel frame implies the joint ceiling for positive storage scale."),
    "CAP-02": ("Exact", "Capacity.floor_bound Capacity.half_angle Capacity.feasible Capacity.attained Capacity.least", "Full common level in complex dimension three. Algebraic minimizers need not lie on a particular exchange trajectory."),
    "RX-03": ("Exact", "Cadence.one Cadence.still Cadence.decoupled", "Assumes the inherited conserving exchange flow. Zero couplings give fixed core, free translation group and constant receiver between jumps."),
    "CADENCE-01": ("Exact", "Cadence.telescope Cadence.recovery Cadence.indexed Cadence.moving Cadence.witness", "Finite pre-jump windows, positive initial external stock for ratios. An aligned native example moves the floor while capacity stays zero."),
    "CADENCE-03": ("Exact", "Cadence.small", "Right continuity at zero dwell gives the lifted native update. For a moved state the displacement per dwell diverges."),
    "BRIDGE-II-01": ("Exact", "Hamiltonian.derivative Hamiltonian.contraction Hamiltonian.complex_rate Hamiltonian.solution", "The chosen isotropic H and contraction convention fix the minus sign. Includes the exponential solution."),
    "BRIDGE-III-01": ("Exact", "Hamiltonian.polar Hamiltonian.chart_derivative Hamiltonian.area Hamiltonian.partial_rate Hamiltonian.symmetric Hamiltonian.integrability", "Positive actions for polar coordinates. On open convex charts, a differentiable clock one-form has a primitive iff the signed rate cross-partials agree."),
    "NRG-05": ("Exact", "Bloch.coefficient Bloch.obstruction Bloch.imaginary Bloch.complex_mode Bloch.larger_ring Bloch.lift_block Bloch.ring_mode", "Nonreal mode on the stated ring of 3q sites for q at least three with distinct positive radii and the nondegenerate gain product."),
    "RET-02": ("Exact", "Returning.cap_return Sectors.strict_stage Sectors.interior_sync Sectors.strict_block Sectors.aligned_return SectorReturn.minimum_return SectorReturn.at_start SectorReturn.fixed", "Regular finite return at the specified PHASE tuple in the radius-three ball. One cyclic entrance into the closed ordinary sixty-degree sector suffices."),
    "RET-03": ("Exact", "Returning.prestage_cost Returning.step_cost Returning.triangle_cycle Returning.chord Returning.angle Returning.exclude_quarter", "The three-update chord and angle bounds exclude the two quarter-phase remainders only."),
    "CZ-01": ("Exact", "Throat.area_identity Throat.positive_wedges Throat.actual_twist Throat.throat Throat.throat_height", "From the shifted section vertices for either hand. A unique positive minimum corresponds to a complementary maximum."),
    "CZ-02": ("Exact", "ContactThreshold.frozen_threshold ContactThreshold.wave_flip ContactThreshold.first_four ContactThreshold.clock_contacts", "Continuous frozen amplitude test and separate twelve-sample clock under the specified clearance hypotheses."),
    "CZ-04": ("Exact", "ChiralStep.native_pair ChiralStep.finite_step ChiralStep.magnitude_criterion ChiralDomains.uniform_gain ChiralDomains.uniform_loss", "Weighted finite-step test and uniform margins on the two supplied closed domains. Entry into those domains is separate."),
    "EARLY-03-01": ("Exact", "SpeedAccount.square_balance SpeedAccount.stable_loss SpeedAccount.speed_balance SpeedAccount.eight_centres SpeedAccount.variance_identity", "Realized path, signed alignment, damping and finite-population decomposition. Saved counts are empirical evidence."),
    "EARLY-04-01": ("Exact", "Uncross.uncross SpeedProfile.component_bound SpeedProfile.profile_bound SpeedProfile.short_chain SpeedChain.source_chain", "Complete component-profile chain including the weighted three-coordinate ordering and stated source bounds."),
    "EARLY-05-01": ("Exact", "Radial.numerator_bounds SignedBands.cancellation SignedBands.collective SignedBands.refinement SpeedEnvelope.radial_enclosure SpeedEnvelope.centre_refines SpeedEnvelope.block_enclosure SpeedEnvelope.full_variance", "Nested signed bounds for one and four segments. Population tests leave an overlap undecided."),
    "ROUTE-04": ("Exact", "OpeningClearance.separator_bound OpeningClearance.hull_envelope OpeningClearance.certified_ratio OpeningClearance.opening_clearance", "Positive widths. Uniform separation beyond 0.0594 times width for each opening and its own convex hull."),
    "GM01:COND-03": ("Exact", "MomentLaw.moment_sq MomentLaw.refinement MomentLaw.magnitude_eq MomentLaw.plane MomentLaw.envelope MomentLaw.attained MomentLaw.reverse MomentLaw.blind", "Assumes the proposed mass and moment laws. The rotated body plane, conjugation sign, sharp bound and both Fourier blind families follow."),
    "GM02:GM02-07": ("Exact", "Ordering.equal_branch Ordering.first_order_work Ordering.gravity_leading Ordering.fourier_leading Ordering.gravity_order Ordering.angular_gap Ordering.response_order", "Equal-body fixed branches with explicit quadratic remainder bounds. Strict ordering in the specified matched load ranges."),
    "GM01:COND-02": ("Exact", "Forces.pair_energy Forces.external_energy Forces.dipole_force Forces.torque Forces.mechanical_rate Forces.conserved Decay.flux_zero Decay.parts FieldWork.gravity_variation FieldWork.gravity_half FieldWork.magnetic_variation FieldWork.magnetic_half FieldWork.remove_self", "Admissible static fields and decaying tests, point approximation for cross terms. Fixed sources on collision-free paths."),
    "PAIR-I-01": ("Exact", "PairedGap.median_unique PairedGap.median_interior PairedGap.crossings PairedGap.patch_plane PairedGap.crossing_tangent PairedGap.transverse", "Uniqueness in the prescribed median-plane family. Exactly the two paired finite triangles are crossed, with normal tangents."),
    "PAIR-I-02": ("Exact", "PairedGap.seam_clearance PairedGap.clear_surface PairedGap.pairwise_clearance PairedGap.plane_obstruction", "Clearance from the filled shell and the other carrier circles. The six contacts cannot all lie in one plane."),
    "THREE-I-01": ("Exact", "Klein.involutions Klein.fibres Klein.coherent Klein.change_variables Klein.invertible Klein.normalized Klein.constant Klein.klein_four Klein.four_distinct", "Homogeneous identities at nonzero discriminant with a coherent square root. Includes the A = 1 constant rational specialization."),
    "THREE-II-01": ("Exact", "Patches.rotate_face Patches.reverse_face Patches.action Patches.incidence Patches.ordered_pair Patches.normal_words Patches.regular", "Finite S3 action on the six whole measurement patches with the chosen label and orientation. No continuous calibration or evolution follows."),
    "VOL-III-01": ("Exact", "Fusion.commute Fusion.untouched Fusion.band_delta Fusion.bridge Tower.tower_linear Tower.guard_boundary Tower.tower_stage", "Tower II band-wide center and staged amplitude rule with incoming selections, labels, normalization data and noise supplied."),
    "VOL-III-02": ("Exact", "Fusion.frontier Fusion.ordered_write Fusion.correction Fusion.reciprocal Fusion.locality Fusion.return_visible Tower.universe_linear Tower.universe_stage", "Ordered local centers and dependency on earlier writes. The selected graph, normalization data and draws are inputs."),
    "PAIR-I-03": ("Exact", "StagedRank.scalar_recovery StagedRank.differential StagedRank.staged_rank StagedRank.kernel_directions StagedRank.exceptional StagedRank.blind_all StagedRank.origin_nondiff", "Real derivative of the sufficient complete staged observation. Generic rank four and exceptional domains including the zero-input qualification."),
    "PAIR-II-02": ("Exact", "PairedSignals.plane PairedSignals.aliasing PairedSignals.power PairedSignals.two_rows PairedSignals.registered PairedSignals.calibrated AngularWindow.moments AngularWindow.scalar_nonzero", "Two-column phasor reduction, positive clearance and the stated sector hypotheses. Recovery needs nonparallel calibrated rows or directional channels."),
    "PAIR-II-03": ("Exact", "PairedSignals.modulus PairedSignals.criterion PairedSignals.finite_pulses PairedSignals.real_histories PairedSignals.swap PairedSignals.common_time", "Exact per-mode cross-phase identity at every finite cutoff from the finite-history amplitude convention. No inference of nonzero net flux."),
    "ROUTE-01": ("Exact", "Regional.sumLaw Regional.exchange Regional.regional Regional.covered", "Local trace and global balance laws supplied. The exterior account includes work outside the ball and the native jumps."),
    "ROUTE-02": ("Exact", "CutDistance.lower CutDistance.cut_distance CutDistance.nearest CutDistance.criterion CutDistance.silent_pair", "Minimum over the periodic cover with the stated empty characteristic and source support. No positive gap inside support."),
    "ROUTE-03": ("Exact", "Launch.receiver_state Launch.native_debit Launch.receiver_gain Launch.positive Launch.before_arrival", "Nonzero empty launch with the specified port equations and launch limits. Receiving precedes each strictly positive eligible arrival bound."),
    "CADENCE-02": ("Exact", "PostJump.area_pre PostJump.gap_retained PostJump.area_post PostJump.ports_identity PostJump.drive_lower PostJump.first_exchange", "Native PHASE step and 0 < φ ≤ 1/100 with inherited launch premises. The positive interval is pointwise in phase and coefficients."),
    "GM06:C02": ("Exact", "Coaxial.geometry Coaxial.clearance Coaxial.pair Coaxial.positive Coaxial.sign Coaxial.centre Coaxial.rim", "Aligned coaxial control only. Finite radii, positive gain, nonzero axial separation. Zero at the center and a signed tangent measurement on the rim."),
    "GM06:C15": ("Exact", "Ports.centre_injective Receiver.proper Receiver.registered Receiver.component LoopLift.fourier", "Held launch, distinct source centers and the cyclically registered finite receiver. The body and circle centers differ."),
    "GM06:C18": ("Exact", "Receiver.upper Receiver.latest Receiver.early Receiver.plateau Receiver.bounds", "Straight delays with a held plateau and zero prehistory. The disk and rim share their latest delay. Strict waiting gives a neighborhood."),
    "PAIR-II-01": ("Exact", "CarrierWork.local_balance CarrierWork.periodic_parts CarrierWork.signed_work CarrierWork.integrated_work CarrierWork.finite_time CarrierWork.tent_integrals ArcTraces.periodic WeakWork.spatial WeakWork.tested_ac WeakWork.weak_derivative WeakWork.distributional", "Signed work, finite-time bounds and local weak formulation against time-dependent tests for the assumed carrier evolution. No claim of solution construction."),
    "INT-02": ("Exact", "CutBalance.short_arc CutBalance.selected CutBalance.cut_geometry CutBalance.outward_orientation CutBalance.signed_cut CutBalance.short_arc_balance CutBalance.strong_balance ArcTraces.traces ArcTraces.energy_integral ArcTraces.arc_ac ArcTraces.arc_ae ArcTraces.arc_integrated", "Geometric cuts and signed arc work with AC time evolution in L² and spatial H¹ representatives. Includes the a.e. and integrated identities."),
    "WT-04": ("Exact", "ZeroPort.decoupled ZeroPort.inherited ZeroPort.separate ZeroPort.normal ZeroPort.stationary ZeroPort.transit", "Zero coupling removes feedback for arbitrary added preparations. Uses inherited uniqueness. Includes positive stationary stock in the adjoint kernel."),
    "WT-05": ("Exact", "Preload.early Preload.reaches Preload.scalar Preload.receiving", "From the specified carrier preload, early uniform convergence, integrating-factor formula and conserved total. Strict receiving just after the first transit."),
    "WT-06": ("Exact", "Preload.early_forcing Preload.elapsed Preload.backward Preload.active Preload.return_energy", "Witness characteristic and stated early envelope. Nonzero return in the double-delay interval, a.e. in time for energy traces. No inference of projected feedback."),
    "WT-01": ("Exact", "SpatialIntegral.formula TimeSlices.entry_value Retarded.clearance_bound Retarded.entry_causal Retarded.causal", "L² histories on finite spatial measures with measurable slice actions, isometric tangent map and strictly positive clearance. The output is clipped to the stated window."),
    "WT-02": ("Exact", "Retarded.future Retarded.adjoint_formula Retarded.same_norm Prehistory.adjoint_support Prehistory.early_window Prehistory.prehistory TangentRead.tangent_adjoint TangentRead.shifted_test", "Hilbert adjoint includes future-shifted test data, support restriction and both prehistory and forward contributions."),
    "GM04:C22": ("Exact", "KernBound.positive KernBound.cauchy KernBound.transverse KernBound.diagonal KernBound.bilinear NewtonKernel.unit_sq NewtonKernel.newton_rate NewtonKernel.hessian_rate NewtonKernel.first_rate NewtonKernel.second_rate NewtonKernel.bound NewtonKernel.derivative_bound NewtonKernel.first_bound", "Differentiated Euclidean Newton Hessian in dual operator norm, via all unit projections away from zero."),
    "GM06:C05": ("Exact", "Green.radial_rate Green.angular_rate Green.turn Green.stokes DiskAverage.taylor DiskAverage.centered DiskAverage.row_bound DiskAverage.disk_bound DiskAverage.average_bound DiskSource.row_size DiskSource.size DiskSource.under DiskSource.disk_rate DiskSource.curve_size DiskSource.disk_derivatives DiskSource.disk_curvature DiskBundle.center DiskBundle.tangent DiskBundle.field_bound DiskBundle.estimate", "Polar Stokes identity under regularity, centered averaging and finite-source error bound from the filled-disk representation with positive clearance."),
    "GM06:C16": ("Exact", "ReceiverBound.weight_eq ReceiverBound.weight_ratio ReceiverBound.shape ReceiverBound.normalize ReceiverBound.rational ReceiverBound.positive ReceiverBound.budget ReceiverBound.sign Translation.extend Translation.shift Translation.vertical Translation.translated Translation.centered NativeDisk.units NativeDisk.axes NativeDisk.weight_sum NativeDisk.aggregate NativeDisk.axial NativeDisk.central_sum NativeDisk.distance NativeDisk.one NativeRim.speed NativeRim.clearance NativeRim.bundle NativeRim.point_error NativeRim.three_terms NativeRim.reversal NativeRim.measure NativeRim.signed", "Finite-area sign and reversal at R ≥ 100w derived with the actual launched weights, displaced centers, full disk clearance and stated regular Hessian field representation."),
    "GM06:C17": ("Exact", "Contour.periodic Contour.quadrature Contour.normalize Contour.fraction Contour.resolution Contour.sample_sign NativeRim.sampled WireRate.unitT WireRate.ray_rate WireRate.tangent_rate WireRate.velocity WireRate.K_rate WireRate.D_rate WireRate.slopes WireRate.gradient_bound WireRate.hessian_bound WireRate.bounds Sampling.clearance Sampling.rates Sampling.curvature Sampling.within Sampling.closed Sampling.certificate Sampling.reassemble Sampling.tolerance", "The wire derivatives give the trace curvature. The signed 1,024-term sum at R = 100w follows under the stated regularity and wire and disk representations. Exact readings."),
    "GM06:C01": ("Exact", "ProbePaths.arc_rate ProbePaths.unit_direction ProbePaths.steady ProbePaths.restore", "Delayed scalar and tangent observations specialize to the steady line integral in arclength. The straight delay and spatial kernel are adopted."),
    "GM06:C20": ("Exact", "ProbePaths.restore ProbePaths.bearings ProbePaths.overlap ProbePaths.sites BrokenPaths.next BrokenPaths.concatenate BrokenPaths.endpoint BrokenPaths.elbow_height BrokenPaths.halfspace BrokenPaths.separate BrokenPaths.nonplanar", "Frames, 84 distinct center sites, two disjoint closed six-edge WT routes and upper nonplanarity. Rim samples are separate."),
    "GM02:GM02-P1": ("Exact", "StaticLoad.native StaticLoad.dictionary StaticLoad.work StaticLoad.source_smooth StaticLoad.pair_smooth", "Connect the native map, adopted posed mass and moment law, and once-counted smooth pair potential."),
    "GM02:GM02-A1": ("Exact", "Stores.store_nonnegative StaticLoad.frozen StaticLoad.feedback StaticLoad.off StaticLoad.neutral_step StaticLoad.loaded", "The adopted quadratic stores and frozen-direction feedback. Neutral switch-off recovers the native step. Conservation assumes a solution of the gains."),
    "GM03:GM03-P1": ("Exact", "StaticLoad.frozen StaticLoad.actual_work StaticLoad.loaded StaticLoad.fourier_path StaticLoad.fourier_pair StaticLoad.exposed_copy", "From the same reached state, compare the stored and neutral copies. The normalized Fourier specialization uses zero baselines and identity poses."),
    "GM01:EXT-01": ("Exact", "PosedSource.bump_smooth PosedSource.bump_integral PosedSource.translated PosedSource.barycenter PosedSource.radial_pose PosedSource.regular PosedSource.stored PosedSource.components PosedSource.density_nonnegative PosedSource.mass_positive PosedSource.mirror_density PosedSource.ensemble PosedSource.ensemble_smooth PosedSource.fixed_pair", "Spatial integrals recover the posed mass and moment from smooth normalized radial profiles. The assignments are proposed static correspondences."),
    "TURN-01": ("Exact", "SmallRotor.sine7_sharp SmallRotor.cosine6_sharp InverseRoot.bounds Boxes.In.mul Enclose.Holds.pair Enclose.Holds.rotate Enclose.Covers.stage Enclose.Covers.advance Turning.enclose Turning.checked Turning.bounds Turning.ratio", "All four mean increment components and the positive signed two-step turn are enclosed directly from the original seed. The squared modulus ratio changes exactly."),
    "TC-01": ("Exact", "Turning.lower_bound Turning.regular Capture.checked Capture.passes Capture.entrance Capture.all_regular StrictCone.span StrictCone.width StrictCone.admitted StrictCone.isOpen_inside Capture.narrow TurnTail.original CloseBox.centered CloseBox.step ConeExclusion.outside ConeEntry.inside FirstEntry.checked FirstEntry.through FirstEntry.first", "Original chain with 150 prestage magnitudes above 87/100 and strict update-50 inclusion. The separate Lab extension proves first entry at 41 for the full ±10⁻⁹ box."),
    "TC-02": ("Exact", "TailEstimate.projection_error TailEstimate.radial_loss TailEstimate.radial_bound TailEstimate.full_estimate TailEstimate.inherited TailEstimate.tail TailEstimate.bound_limit TailEstimate.convergence TurnTail.from_cone TurnTail.original EntryTail.nine EntryTail.uniform", "The trajectory converges to the cube-qualified profile up to a common phase. The paper’s full-state error envelope starts at j = n − 50, also for the Lab extension."),
    "TC-03": ("Exact", "TurnOpen.direction TurnOpen.continuous_pair TurnOpen.continuous_step TurnOpen.continuous_path TurnOpen.neighborhood_above Capture.turns Capture.nearby TurnTail.neighborhood FirstEntry.early_turn EntryTail.uniform", "Qualitative neighborhood preserving K > 1/100 and strict admission at step 50. Separate quantitative box for first entry and relaxation, with entrance-dependent limiting phases."),
    "GM04:C04": ("Exact", "CircleWire.line_rate CircleWire.identity CircleWire.curl CircleWire.axial_distance CircleWire.axial CurlDisk.radius_rate CurlDisk.angle_rate CurlDisk.regular CurlDisk.rim CurlDisk.curl CurlDisk.green CurlDisk.field_disk CurlDisk.potential_disk Dipole.axial_factor Dipole.equator Dipole.clearance Dipole.region Dipole.center_term Dipole.remainder Dipole.far_field Dipole.projected Dipole.norm_bound SourcePotential.derivative SourcePotential.identity", "Curl and axis for a circular wire in its oriented frame. The disk potential and Hessian representation require disk clearance. The Euclidean remainder bound is uniform over directions."),
    "OUTER-02": ("Exact", "RidgeClosure.two_incident RidgeClosure.neighbour RidgeClosure.adjacent_side RidgeClosure.connected RidgeClosure.ridge_closure FacetStars.complete", "Nonempty facet lists close under genuine supporting sides for finite generators with normalized supports. The specific A–B supports need their own verification."),
    "GM02:GM02-02": ("Exact", "RadialSource.tangent RadialKernel.divergence CrossEnergy.double_newton CrossEnergy.double_hessian CrossEnergy.density_pair CrossEnergy.finite_rate", "Exact cross energies of disjoint finite radial densities via spatial integration and two derivatives of the Newton mean."),
    "NPC-01": ("Exact", "NormalSpectrum.stable_from_spectrum NormalDescent.local_descent NormalSpectrum.spectral_descent", "Strict spectral tests at a positive fixed profile imply local potential descent for the full native step off the common-phase circle."),
    "A-03": ("Exact", "DeckVariation.normal_derivative DeckVariation.stable_orbit DeckVariation.unstable_orbit Floquet.complex_radius NeutralDecay.attraction NeutralDecay.algebraic_rate TransientWitness.neutral_comparison", "Ordered transverse real growth test for regular lifted periodic orbits and a neutral nonlinear counterexample. Complex radius identification is separate. The sampled region remains numerical evidence."),
    "CZ-03": ("Exact", "ZSeed.start ZStep.full_step ZClock.covers_chain ZRead.uniform ZTable.four_updates ZFaces.first ZContact.certificate", "Exact closed twelve-coordinate input box through four native updates. All five table rows, central-prism bounds and finite PLUS sections at zero twist with the fixed schedule."),
    "OUTER-01": ("Exact", "OuterLines.coordinate OuterLines.bijective OuterTransition.surrounds OuterTransition.normalize OuterEnvelope.classification OuterEnvelope.inventory_eq OuterEnvelope.unique_interior_partition OuterCases.sizes", "Complete normalized supports of the closed A–B envelope with endpoint mergers and unique interior transition. Exact integer and radical signs cover the open chambers."),
    "OUTER-03": ("Exact", "OuterTransition.patches OuterTransition.regrouping OuterTransition.fold_equation OuterTransition.edge_iff OuterTransition.edge_counts OuterTransition.event_intersection OuterTransition.edge_intersection", "Six patch replacements with 38 retained facet label sets, using the finite supports and their actual sides."),
    "OUTER-04": ("Exact", "OuterEnvelope.classification OuterEnvelope.no_ten", "All maximal supports have fewer than ten distinct positions, including at the endpoints."),
    "GM01:COND-01": ("Exact", "BoundCurrent.continuity BoundCurrent.ensemble_moment TransverseMode.solution CurrentPotential.scalar CurrentPotential.vector ExteriorField.dipole FrozenFields.gravity_decay FrozenFields.magnetic_decay FrozenFields.radial_laws FrozenFields.field_energy DecayLaw.unique DecayLaw.magnetic NewtonInverse.scalarInverse NewtonFields.gravity_iff NewtonFields.magnetic_iff NewtonFields.ensemble_iff NewtonFourier.window_exists NewtonFourier.potential NewtonFourier.constraints", "All-space decaying smooth field solutions, bound currents, exterior formulas and nonzero transverse Fourier projection via smooth expanding windows. Prescribed compact smooth sources and field equations."),
    "SRG-ATTR-03": ("Exact", "ReturnClock.at_frame TubeSurface.coordinate TubeStart.initial TubeCheck.derivative_cert TubeCheck.centre_cert TubeCheck.first_cert TubeBounds.rows TubeAttraction.blocks TubeConclusion.return_map TubeOrbit.advance_blocks TubeOrbit.response", "At 1/32 the full 800-update RETURN map has a common local attracting fixed point in both boxes. All five exact saved starts enter after one block and converge at every fixed frame offset."),
    "RD-01": ("Exact", "D1Aligned.analytic_profile D1Domain.matched D1Domain.witnesses D1Domain.zero_selected", "Common neighborhood over the complete h interval with the normalized analytic chiral solution, aligned branch and actual native witnesses. Includes the generator endpoint."),
    "RD-02": ("Exact", "ResponseDrift.response_factor D1Quotient.rate_factor D1Quotient.uniform_division D1Signs.sign_comparison D1Ray.actual_limit D1Correspondence.local_correspondence D1Correspondence.leading_ratio", "The two analytic factors are positive on one neighborhood for every step in [0,1/4]. The selected rate and normalized response have identical zeros and signs there."),
    "RD-03": ("Exact", "ResponseDrift.generator ResponseDrift.raw_normalized DriftScaling.scales DriftScaling.nonzero_limits", "Small-step orders at fixed distinct coefficients on the stated local branches with the inherited analytic selected quotient and positive generator value."),
    "RD-04": ("Exact", "SelectedAdvance.radial_fixed SelectedAdvance.conjugate_step SelectedAdvance.conjugate_rate SelectedAdvance.distinct_states SelectedAdvance.nonselection", "Native conjugate and aligned witnesses at identical parameters given the selected nonzero relative equilibrium. An assigned aligned response cannot select the realized advance."),
    "DRIFT-01": ("Exact", "TwistBalance.finite_balance TwistBalance.generator_balance TwistBalance.lowerJet_coefficient D1Domain.witnesses D1Ray.actual_jets D1Ray.actual_limit D1Uniform.uniform_drift D1Orders.two_parameters SelectedAdvance.conjugate_rate", "The selected native branch has the explicit cubic alternating drift with a uniform fifth-order remainder on the centered plane. Conjugation reverses the signed advance."),
    "RX-01": ("Exact", "PeriodicExchange.free_group ExchangePorts.drive_deriv ExchangePorts.port ExchangeData.tent_reading ExchangeData.circle_exchange ExchangeFrame.prepared_feedback ExchangeFrame.matched_storage ExchangeWork.sites_C1 ExchangeWork.integrated ExchangeWork.dependence_both", "Exchange-only mild solutions on the L² circle with finite profiles and matched positive weights. Uniqueness and storage hold forward and backward. The stronger spatial Sobolev upgrade is separate."),
    "G-02": ("Exact", "Flip.crossing Flip.onset Flip.small FlipBlock.eigensystem FlipBlock.compression FlipResult.slaving FlipResult.radial_spectrum FlipResult.reduced FlipHost.unique_host FlipHost.pinned M2Pre.pre_jet M2Linear.linear_projection M2Linear.quadratic_projection M2Taylor.real_residual M2Taylor.pinned_remainder M2Moving.Input.moving M2Arc.arc_imag M2Centre.centre_limit M2Germ.joint_analytic M2Germ.analytic_germ M2Germ.slope_remainder M2Slide.mixed_origin M2Slide.slide_negative M2Parity.even_joint M2Partials.mixed_error M2Partials.fixed_derivatives M2Window.normal_from_box M2Projected.box_error M2Projected.projected_normal M2Projected.projected_cycle ABCStart.start ABCPositive.Germ.lift ABCCycle.local_exchange ABCStable.stable_origin ABCColumn.column_zero ABCSuscept.susceptibility ABCVelocity.Germ.direction ABCVelocity.Germ.scale_positive ABCTangent.Germ.tangent_identity ABCGrowth.tangent_strict ABCGrowth.transverse_strict ABCAttract.attract_rate ABCPhaseLift.phase_lift ABCAttracting.Germ.native_attraction ABCAttracting.supercritical ABCLocalUnique.Germ.native_unique ABCAxial.Germ.axial_cycle ABCPrefactor.prefactor_bound ABCPrefactor.Germ.scale_axial ABCScale.Germ.scale_error ABCEigenSymmetry.central_origin ABCEigen.left_pair ABCEigenSlope.Germ.left_slope ABCLeftMode.Germ.critical_pair ABCEvenRate.Germ.mult_error ABCMultiplier.Germ.multiplier", "Supercritical local native period two with one limiting rotation, nonzero signed readouts, square-root scaling and the two-step multiplier on the full quotient. No explicit positive radius or interval."),
    "G-03": ("Exact", "CriticalHost.bracket CriticalSeed.seed CriticalSeed.parameter FlightRun.checked FlightHorner.accuracy FlightTurn.sine_correct FlightTurn.cosine_correct FlightStep.Contains.output FlightTheorem.propagation FlightTheorem.at_300 CriticalProjection.Data.saved EntranceSlope.last_update EntranceTail.capture CriticalCapture.capture FlightTheorem.entrance CaptureTrap.pinned", "The exact Fourier trajectory enters Up at 301. Its two-step map contracts on the full box at rate at most 4789/5000. The two native limits share a rotation and have opposite signed readouts. No first-entry claim."),
    "ABC-01": ("Part", "ABCTests.pass ABCTests.adjacent ABCGlue.graph ABCGlue.graph_unique ABCImplicit.nonsingular ABCAnalytic.analytic ABCGerm.jet_test ABCOnset.solved ABCOnset.anchored ABCOnset.leading ABCMixed.mixed_exact ABCGerm.identify_normalized ABCTerminal.terminal_root ABCTerminal.repaired ABCConnection.connection ABCConnection.pinned ABCRoot.root_smooth M2Centre.centre_limit ABCClose.zero_root ABCClose.supply_continuity ABCClose.certified ABCClose.from_estimates M2ArcGerm.numerator_order M2ArcGerm.divided_germ M2ArcGerm.divided_analytic M2ArcGerm.centre_right_derivative ABCParam.real_terms ABCParam.imag_terms ABCFull.full_limit ABCRegular.dense_corrections ABCRegular.numerator_smooth ABCDivide.smooth_divide_parametric ABCInvert.limiting_injective ABCInvert.limiting_affine ABCImplicitLocal.germ_ift_of_order ABCStart.extended_smooth ABCStart.start ABCPositive.Germ.lift ABCPositive.Germ.amplitude ABCCycle.Germ.exchanged ABCCycle.Germ.link ABCCycle.local_exchange ABCLocalUnique.Germ.local_unique ABCLocalUnique.Germ.native_unique ABCScale.Germ.scale_error ABCAttracting.supercritical ABCConstants.checked_constants ABCConstants.constants ABCTail.cos_tail ABCTail.sin_tail ABCTailBounds.tail_bounds ABCTailSweep.enc_trig ABCIdentity.exact_formula ABCTransport.par_sound", "Local onset and terminal results, 128 arithmetic tests, 127 joins, exact divided residual at positive regular points, constant enclosures and rigorous value and derivative tails. The full numerical sweeps and their application are separate obligations."),
    "ABC-02": ("Exact", "BranchChart.read_slice BranchChart.identify BranchChart.exchange Alternating.Exchanged.lift Alternating.Exchanged.primitive Alternating.Exchanged.neutral Alternating.Exchanged.distinct Alternating.Exchanged.reversal", "A regular exchanged quotient cycle lifts to a primitive native two-cycle and a neutral phase family. Existence along the entire connected branch is the separate ABC-01 question."),
    "ABC-03": ("Exact", "StripCase.paper_cycle StripLift.strip StripLift.native_convergence StripLift.connected_strip", "Under the inherited M2 host and eigenvalue enclosures, the terminal family has transformed derivative norm below 0.9601 and a common asymptotic phase. Identification with a supplied continuous branch uses endpoint uniqueness. Only the stated terminal strip."),
    "CREDIT-01": ("Exact", "LaunchDebit.nonzero LaunchDebit.early ActualCredit.payment_bound ActualCredit.credit", "Initial debit, later positive credit and net gain along one empty launch with nonzero drive and the stated rate threshold."),
    "ACCESS-01": ("Exact", "TentMetric.mass TentSlope.derivative_exists TentPort.generator OrbitSlope.strong ExchangeSlope.strong LaunchFlow.actual AccessFlow.change_deriv AccessFlow.prepared AccessFlow.access", "Coherent empty launch at the specified yaw, phase and positive tuple with the external rate bound. The combined stock at 1/ν exceeds 1053/4096 of joint capacity on the actual exchange trajectory."),
    "CAP-03": ("Exact", "TransferStock.measured TransferStock.transfer", "The live solution and the comparison trajectory give the stated concentration and recovery under the quantitative rate hypotheses."),
    "RECEIVE-01": ("Exact", "LaunchTangent.lift_eq LaunchEigen.link_rank ReceiveError.estimate ReceiveStocks.recovery ReceiveFamily.feasible ReceiveFamily.preparation", "The full lifted exchange obeys the intermediate receiver and later recovery bounds for a feasible small coherent launch, at the stated rate and damping thresholds."),
    "WT-03": ("Exact", "DrivenSite.exists_evolution DrivenDynamics.duhamel DrivenDynamics.work_to DrivenDynamics.coupled ChannelHistory.arrival ChannelBalance.within_storage ChannelMotion.characteristic DoubleIntegral.asNest_norm DoubleIntegral.surjective TimeChart.cut_commutes SpatialJoin.dup_norm SpatialReceiver.weak_formula TransportSystem.evolution DrivenPath.follows_unique DrivenPath.full_work GlobalTransport.global_transport", "Unique continuous forward mild path for prepared energy data on the declared separated, measured geometry. Both delay lines have the required support and total storage is constant at every nonnegative time."),
    "HISTORY-01": ("Part", "Historical.matched Historical.changed_profile Historical.zero_angle PassiveContract.matched_runs PassiveContract.identifiable HistoryRows.read_new HistoryRows.with_terminal HistoryRows.initial_only HistoryRows.refresh_iff HistoryRows.nonzero_cache", "Matched raw dynamics and full staged and EMA sample alignment for every length under matched ticks and constructor policy. Production provenance and runtime behavior remain separate."),
    "KERNEL-01": ("Part", "AxialLedger.seven AxialLedger.prediction PassiveContract.erase PassiveContract.prediction_only PassiveContract.rejected_iff PassiveContract.supplied PassiveContract.false_parent AxialChecks.snapshot AxialChecks.congruent AxialChecks.budget", "Seven snapshot residuals, congruence and rotation checks, optional comparison and passive erasure in exact arithmetic. Binary64 equivalence and runtime provenance remain external."),
    "GM06:C23": ("Exact", "LoopTables.all_fifteen LoopTables.reported_bounds LoopTables.coax_agreement LoopTables.native_agreement", "Exact rounding of all 15 reported controls from saved decimals and agreement checks against the other saved estimates. This is a finite transcription claim only."),
    "F-01": ("Exact", "AngularLift.orbit AngularProjection.denominator AngularProjection.numerator AngularProjection.recurrence FiniteAngle.positive_projection FiniteAngle.finite_angle", "For every fixed update and angle, the actual phase-off native orbit has the signed fourth-order angular term on the positive-projection branch."),
    "F-02": ("Part", "AngularSystem.system AngularSystem.historical AngularLimit.coefficient_limit AngularLimit.variation_limit AngularExchange.perturbation AngularMajorant.uniform_chart AngularChart.conjugacy AngleRatio.divide AngleRatio.remove AngleRatio.safe AngleRatio.jets PhaseTrace.isolated PhasePowers.H1 PhasePowers.H3 PhasePowers.H5 PhaseIncrement.phase_rows PhaseNative.native_response PhaseOrbit.shape PhaseAngle.native_insertion PhaseAngle.first_step PhaseTransport.variation PhaseVariation.phase_limit PhaseVariation.exchange PhaseModes.ampX PhaseModes.ampU PhaseModes.ampV PhaseModes.ampW PhaseAmplitude.Shape.pre PhaseBlend.interpolate_amp PhaseDifferential.interpolate_pre PhaseDifferential.Path.sync PhasePath.native_path PhasePath.velocity_shape PhaseFinite.finite_response PhaseFinite.iterated_limit PhaseSlice.Window.differentiate PhaseCoefficient.fourth_ratio PhaseJoint.limit_coefficient PhaseArctan.uniform_angle PhaseQuotient.scaled_exchange", "Full shared-strength derivative for every finite orbit and the iterated limit. The limiting coefficient follows given common analytic slices and scaled chart bounds. Their construction is open."),
    "ATLAS-F-01": ("Part", "FiniteAngle.finite_angle Resonance.window Resonance.all_degrees Resonance.clear Resonance.boundaries Resonance.historical AngularChart.low_degrees AngularChart.high_degree AngleRatio.denominator AngleRatio.uniform PhaseIncrement.phase_angle PhaseMeasure.angle_deriv PhaseTransport.historical_limit PhaseVariation.phase_limit PhasePath.native_path PhaseCoefficient.base_response PhaseFinite.finite_response PhaseFinite.iterated_limit PhaseJoint.limit_coefficient PhaseQuotient.Scaled.uniform PhaseQuotient.scaled_exchange", "Finite native angular coefficients at zero and first order in phase strength, including all insertions. Exchange to the limiting angle still needs the analytic chart estimates."),
    "EARLY-01-01": ("Exact", "EarlyMotion.current EarlyMotion.carriedA EarlyMotion.next_centre EarlyMotion.discrepancy EarlyMotion.fixed_offsets EarlyMotion.carried SwitchTape.sign_matters SwitchTape.open_at SwitchTape.totals SwitchTape.replay", "Bounded model reconstruction with recorded randomness. The exact-real motion and display laws are separated and all engine C sign histories are checked on the saved gain and draw tape. No binary64 trajectory equivalence."),
    "EARLY-02-01": ("Exact", "RepeatedDrive.tested RepeatedDrive.mean_table RepeatedDrive.renewed PulseCheck.saved PulseCheck.no_match PulseCheck.pulse", "Finite saved population. All 32 per-center restart comparisons exceed 15× and all 1,400 same-phase comparisons differ in their bits. File extraction and the earlier RNG checkpoint remain external."),
    "GM01:INH-04": ("Exact", "Attachment.transport_commutes Retarded.adjoint_formula MassShell.correspondence Accounting.product_for_mass Accounting.calibration MassTest.rate MassTest.obstruction MassTest.recalibrate ScreenedTriad.analytic_branch WeightedTriad.native_branch WeightedTriad.conjugacy WeightedTriad.form WeightedTriad.positive WeightedTriad.self_adjoint WeightedTriad.unique_weights ChannelHistory.arrival DrivenDynamics.work_to GlobalTransport.global_transport RouteDelay.detour_detected RouteDelay.pulse_iff MassHistory.same_shell MassHistory.native_criterion MassHistory.incompatible", "Inherited response metric and screened branch on the GM01 triad, declared WT causal channels with storage, and conditional collinear SRG shell. No physical calibration, spacetime metric or assignment of a route."),
    "GM01:EXT-02": ("Part", "FrozenFields.radial_laws Accounting.virtual_work Accounting.match_mass MassTest.response MassTest.two_scales SmoothResponse.external ResponseProbe.identifies ResponseProbe.posed ResponseProbe.calibrated ResponseProbe.degeneracies", "All variations determine force and torque for prescribed smooth sources. Matched work and acceleration identify both masses off the two degeneracies. Physical field and force laws remain external."),
    "GM03:GM03-09": ("Part", "Bindings.freeze Bindings.passive Bindings.rescale Bindings.no_energy_decoder Accounting.store_ambiguity FourierDomain.exclusion FourierDomain.path CarrierSwitch.inherited CarrierSwitch.older_active CarrierSwitch.fitted_mismatch TrialSwitch.fourier_trial", "PHASE domain exclusion, RX and WT switch tests, and exact Fourier successor mismatch even with equal energy. The documentary comparison and other conceivable coupling laws are outside these tests."),
    "GM05:C21": ("Part", "LoopWork.signed_cost Accounting.donor Bindings.donors Bindings.receiver LoopScope.passive LoopScope.no_response LoopScope.sign_record LoopScope.unforced_agreement LoopScope.extra_work LoopScope.continuum", "Passive triad histories cannot distinguish inputs. All axial records and silence still admit distinct registered responses. A continuum of funded splits meets the same launch cost. Actual donor and feedback laws remain unspecified."),
    "ATLAS-01": ("Part", "AtlasCensus.census AtlasCensus.once AtlasCensus.classes AtlasCensus.dispositions AtlasCensus.unresolved AtlasCensus.depth AtlasReview.reconcile AtlasReview.references AtlasReview.receipts AtlasReview.qualified", "75 rows, 347 artifact references, 67 preserved and eight reassessed, 138 saved passes and two open runtime caveats. Transcription and review judgments remain documentary."),
    "SRG-ORIG-01": ("Part", "OperatorHistory.section_circle OperatorHistory.mean_bound OperatorHistory.same_motion OperatorHistory.stencil OperatorHistory.example_pair OperatorHistory.swap_iff TowerRow.skipped TowerRow.inside_iff TowerRow.constant_input TowerRow.domain TowerRow.band TowerRow.index_iff TowerRow.boundary", "Minor-circle, motion, January stencil and March exchange criteria, Tower II guards, ordering and static band reindexing. Historical choices and lineage remain documentary."),
}


def lake(*args, capture=False):
    return subprocess.run(["lake", *args], cwd=ROOT, check=True, text=True,
                          encoding="utf-8", stdout=subprocess.PIPE if capture else None).stdout


def parse():
    paths = sorted((ROOT / "TriOctagon").rglob("*.lean"))
    imports = (ROOT / "TriOctagon.lean").read_text(encoding="utf-8")
    modules = set(re.findall(r"^public import TriOctagon\.(\S+)", imports, re.M))
    if modules != {p.stem for p in paths}:
        raise SystemExit("Import every module in TriOctagon.lean")
    named = {}
    deps = set()
    for path in paths:
        contents = path.read_text(encoding="utf-8")
        deps.update(re.findall(r"^(?:public )?import (Mathlib\.\S+)", contents, re.M))
        # A module can open a nested namespace then return to the parent.
        # Lean's audit checks all fully qualified names computed here.
        namespaces = []
        for line, text in enumerate(contents.splitlines(), 1):
            if text.startswith("namespace "):
                namespaces.append(text.split()[1])
            elif namespaces and text.split() == ["end", namespaces[-1]]:
                namespaces.pop()
            namespace = ".".join(namespaces)
            if match := re.match(r"^(?:@\[.*?\] )?theorem ([^\s:(]+)", text):
                key = f"{path.stem}.{match[1]}"
                if key in named or not namespace or not namespace.startswith("TriOctagon."):
                    raise SystemExit(f"Unrecognized theorem line in {path}:{line}")
                named[key] = (f"{namespace}.{match[1]}", f"TriOctagon/{path.name}#L{line}")
    return modules, named, sorted(deps)


def check_claim_links(named):
    """Catch a missing or renamed theorem before the costly Lake build."""
    errors = []
    for claim, (status, keys, _) in LINKS.items():
        if status not in {"Exact", "Part"} or not keys.split():
            errors.append(f"{claim} needs an Exact or Part label and a theorem")
        for key in keys.split():
            if key not in named:
                errors.append(f"{claim} refers to missing theorem {key}")
    if errors:
        raise SystemExit("\n".join(errors))


def audit(named):
    log = lake("env", "lean", "Audit.lean", capture=True)
    found = {tuple(line.split()[1:]) for line in log.splitlines() if line.startswith("checked ")}
    for key, (full, _) in named.items():
        if ("TriOctagon." + key.split(".")[0], full) not in found:
            raise SystemExit(f"Missing elaborated public theorem {full}")
    print(log.strip().splitlines()[-1])


def theorem_index(modules, named):
    out = ["# Theorem index", "",
           f"Lean checked **{len(named)} named public theorems in {len(modules)} modules**. "
           "The count excludes private lemmas, generated equations, projections and constructors. "
           "Several theorems can support one research claim. Follow a link to inspect the hypotheses and proof.",
           "", "Reproduce with `python verify.py`. See the [claim register](COVERAGE.md) for source scope.", ""]
    for mod in sorted(modules):
        entries = [(name, link) for k, (name, link) in named.items() if k.startswith(mod + ".")]
        out += [f"## {mod} · {len(entries)}", ""]
        out += [f"- [`{name}`]({link})" for name, link in entries]
        out += [""]
    return "\n".join(out)


def register(named):
    data = json.loads(PAPERS.read_text(encoding="utf-8"))
    if data["pin"] != PIN or set(LINKS) - {c[0] for c in data["claims"]}:
        raise SystemExit("Reconcile the claim map with the pinned atlas")
    counts = Counter(LINKS[c[0]][0] if c[0] in LINKS else "Pending" for c in data["claims"])
    out = ["# Claim register", "",
           f"The portable [Science Atlas](../notebook/045_Science_Atlas/README.md) has "
           f"{len(data['papers'])} paper records and {len(data['claims'])} linked claims at "
           f"[`{PIN[:8]}`](https://github.com/pzychozen/trioctagon-physics/tree/{PIN}). "
           "Each claim ID links to the first cited source location. The full premises, other sources "
           "and exclusions are in the Lab’s Sources view.", "",
           f"- **Exact · {counts['Exact']}** means Lean proves the stated mathematical result under the recorded premises.",
           f"- **Part · {counts['Part']}** identifies the narrower result shown in the row.",
           f"- **Pending · {counts['Pending']}** means no proof is assigned here. This includes open questions, "
           "proposed physical laws, historical accounts, numerical observations and engineering records. "
           "Some need evidence or a choice of model before they can be formalized.", "",
           "Matching a research claim to a formal statement requires judgment. The build checks the linked names against Lean. "
           "The [theorem index](THEOREMS.md) also includes results outside this catalog, such as the clock "
           "threshold and three-panel measurement. A source display, label or equation is not a theorem count.",
           ""]
    for pid, title, lane, edition, fileidx, _ in data["papers"]:
        path = quote(data["files"][fileidx][0], safe="/")
        out += [f"## [{pid} · {title}]({BASE}{path})", "", f"{lane} · {edition}", "",
                "| Source | Status | Atlas statement | Proof and scope |", "| --- | --- | --- | --- |"]
        claims = [c for c in data["claims"] if c[1] == pid]
        if not claims:
            out += ["| — | — | No linked claim in the portable atlas | — |"]
        for cid, _, statement, _, refs, _ in claims:
            idx, line = refs[0]
            ref = BASE + quote(data["files"][idx][0], safe="/") + f"#L{line}"
            status, keys, note = LINKS.get(cid, ("Pending", "", ""))
            links = ", ".join(f"[`{k}`]({named[k][1]})" for k in keys.split())
            statement = " ".join(statement.split()).replace("|", "&#124;").replace("<", "&lt;")
            out += [f"| [{cid}]({ref}) | {status} | {statement} | {links} {note or '—'} |"]
        out += [""]
    if {c[1] for c in data["claims"]} - {p[0] for p in data["papers"]}:
        raise SystemExit("Claim refers to an unknown paper")
    print("Claim register", dict(counts))
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare", action="store_true", help="fetch the required mathlib cache")
    parser.add_argument("--write", action="store_true", help="regenerate indexes after a successful audit")
    args = parser.parse_args()
    modules, named, deps = parse()
    check_claim_links(named)
    if args.prepare:
        lake("exe", "cache", "get", *deps)
    lake("build")
    audit(named)
    for name, body in [("THEOREMS.md", theorem_index(modules, named)), ("COVERAGE.md", register(named))]:
        target = ROOT / name
        if args.write:
            target.write_text(body, encoding="utf-8", newline="\n")
        elif not target.exists() or body != target.read_text(encoding="utf-8"):
            raise SystemExit(f"{name} is stale. Review the source changes and run python verify.py --write")
    print(f"Verified {len(named)} named public theorems across {len(modules)} modules.")


if __name__ == "__main__":
    main()
