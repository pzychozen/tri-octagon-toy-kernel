# The folded shell and face states

Run `lake build TriOctagon.Shell TriOctagon.Transport` from the Lean directory.
Both modules use the namespace `TriOctagon.Shell`. Every length uses panel
width one. The panel order is A = P1 = 0, B = P2 = 1, C = P3 = 2.

## Static geometry

[Shell.lean](TriOctagon/Shell.lean) follows [Paper C v1.0.1, §§2–7 and Appendix B](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_C/publication/v1.0.1/PAPER_C_EXACT_TRIOCTAGON_GEOMETRY_PUBLICATION_v1.0.1.md),
[Atlas 03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_03_folded_geometry/TRIOCTAGON_ATLAS_03_FOLDED_GEOMETRY_SOURCE_PACKET_v0.1.md)
and the [exact geometry definitions](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/geometry.py).

| Theorem or group | What Lean proves |
|---|---|
| `hinges`, `free_edges`, `all_closures`, `principal_closure` | The two hinges match for every fold angle. Free-edge coincidence holds exactly at β = 2kπ ± π/3 for integer k. The only solution in [0, π] is π/3, measured from the reversed stacked-flat start. |
| `canonical_fold`, `panel_isometry`, `all_edge_lengths` | The algebraic embedding agrees with that fold. Each panel preserves squared distances and its eight squared edge lengths are (√2 − 1)². |
| `welded_realization`, `welded_unique`, `weld_iff` | All 24 material corners map to the specified welded coordinates. Two coincide exactly when the face cycles give them the same label. Strict order of the x and z coordinates and a finite injectivity check separate the 18 labels. |
| `counts`, `euler`, `seam_partition`, `pairwise_adjacency`, `opposite_seam_orientations`, `two_simple_rims` | The material cycles give 18 vertices, 21 edges and 3 faces with Euler characteristic zero. Each pair of faces shares one oppositely traversed seam. The 18 other edges form two disjoint simple nine-edge loops. Finite list checks use Lean's `decide`. |
| `corners_inside`, `unit_segments`, `band_iff` | Using the width, height and diagonal inequalities for a closed octagon, the horizontal section equals the three full unit segments exactly for \|z\| ≤ (√2 − 1)/2. The proof of maximality tests whether the right hinge point remains present. |

The table uses perimeter segments as sets. It makes no planar measure claim.
The [embedding](TriOctagon/Embedding.lean) identifies the geometric seams, vertex links and nonplanar rims. The [annulus proof](TriOctagon/Annulus.lean) constructs an explicit homeomorphism from the circle times the closed interval [−1,1] onto the actual surface.

The [placement proof](TriOctagon/Placement.lean) rotates and translates the three tangent-aligned [Paper D](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_D/v0.1.1/PAPER_D_REFERENCE_SCAFFOLD_v0.1.1.md#L327) face charts into Paper C order 3,1,2. Each directed edge supports the entire convex hull. Every vertex off that edge lies strictly on its left, including in the unequal-length case.

## The observable attached to the faces

[Transport.lean](TriOctagon/Transport.lean) follows
[Paper C §9](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_C/publication/v1.0.1/PAPER_C_EXACT_TRIOCTAGON_GEOMETRY_PUBLICATION_v1.0.1.md),
[Paper B v0.1.2](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_B/publication/v0.1.2/PAPER_B_TRIADIC_CHIRALITY_AND_ORIENTATION_GEOMETRY_PUBLICATION_v0.1.2.md),
[Atlas 04](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_04_face_state_chirality/TRIOCTAGON_ATLAS_04_FACE_STATE_CHIRALITY_SOURCE_PACKET_v0.1.md)
and the [face attachment, §§3–5](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/folded_face_state/FOLDED_FACE_STATE_ATTACHMENT_v0.1.md).
The [adapter](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/face_state.py) chooses the real direction
tᵢ = e_z × nᵢ, imaginary direction e_z, and zero relative phase. These are
explicit conventions. No clipping restricts vector length to the finite face.

| Theorem or group | What Lean proves |
|---|---|
| `normal_unit`, `normal_pair`, `panel_offset`, `oriented_frame`, `panel_coordinates` | The outward normals are horizontal unit vectors with pairwise dot −1/2. The oriented frames agree with displacements from each panel centre. |
| `encode_decode`, `decode_dot`, `triad_isometry` | Every complex coordinate round-trips, including zero. Decoding preserves the real inner product per face and total squared norm. |
| `ambient_projection`, `decode_encode_iff`, `transport_kills_normal` | The ambient extension subtracts the normal component. Round-trip equality holds exactly on the tangent plane. |
| `transport_compose`, `transport_roundtrip_iff`, `transport_tangent`, `projected_rotation` | With destination index first, transports compose for all ambient vectors. They agree with the matched C₃ rotation on source tangents. For arbitrary inputs the output is the rotated vector projected onto the destination plane. |
| `signed_area`, `area_triple` | The signed areas in BC, CA, AB order give Re Ω × Im Ω. These are transported state areas. |
| `rotate_three`, `rotate_panel`, `vertical_panel`, `horizontal_panel`, `turn_decode`, `vertical_decode`, `horizontal_decode` | Point rotation uses the centroid axis (0, √3/6, 0), while free vectors use its linear part. Rotation advances the panel index. Vertical reflection swaps A and C and induces negative conjugation. Horizontal reflection induces conjugation. |

These results verify generator actions without proving that the generators
exhaust the spatial symmetry group. The statements concern exact arithmetic
and three chosen tangent planes. Surface fields, seam laws, physical units,
floating-point conversion checks and changes to the recurrence are outside
their scope.

## Separate cycle spectrum

[Spectrum.lean](TriOctagon/Spectrum.lean) uses the namespace
`TriOctagon.Spectrum` and is checked by `lake build TriOctagon.Spectrum`.
It uses the [native linear graph term](TriOctagon/Native.lean) and
[cycle pullback](TriOctagon/Cover.lean) from
[Paper A §§2–5](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_A/publication/paper_A_publication.md)
and [Atlas 02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_02_cycle_covering/TRIOCTAGON_ATLAS_02_3_TO_12_COVERING_SOURCE_PACKET_v0.1.md).
This cycle index is independent of the material vertex labels above.

For any nonempty n-cycle, the mode at frequency j is
exp(2π i j k/n) at sample k. The analysis coefficient uses the opposite sign
and divides the sum by n. The native Laplacian counts both incidences, including
the two copies of the same neighbor for n = 2.

| Theorem or group | What Lean proves |
|---|---|
| `mode_phase`, `lap_mode`, `sine_dispersion`, `graph_mode` | The signed Laplacian eigenvalue is λⱼ = 2 cos(2πj/n) − 2 = −4 sin²(πj/n). The graph step multiplies that mode by 1 + gλⱼ. |
| `alternating` | On 2m sites with m positive, mode m changes sign at each adjacent site and has eigenvalue −4. |
| `coefficient_mode`, `reconstruction` | The coefficient of a single mode is one at its frequency and zero elsewhere. Every complex ring state reconstructs exactly from its coefficients. |
| `period_iff_support`, `three_of_twelve` | A state repeats after shift d exactly when every nonzero coefficient satisfies jd = 0 modulo n. For shift 3 on 12 sites, the allowed frequencies are 0, 4 and 8. |
| `mode_lift`, `eigen_lift` | Raw q-fold repetition sends base mode j to enlarged mode qj and preserves its eigenvalue. Both q and the base size are positive. |
| `spectrum_twelve` | Frequencies 0 through 6 give 0, −2 + √3, −1, −2, −3, −2 − √3 and −4 respectively. Frequencies 7 through 11 repeat the values at 5 through 1. |

Spatial alternation and linear graph multipliers alone do not establish
temporal alternation or transverse stability of the nonlinear recurrence.
