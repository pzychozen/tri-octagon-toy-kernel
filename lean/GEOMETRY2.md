# The annulus and its Euclidean symmetries

Run `lake build TriOctagon.Annulus TriOctagon.ShellGroup`. All results use
`TriOctagon.Shell` and extend [the width-one construction](SHELL.md).
They cover [Paper C §§5 and 9](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_C/publication/v1.0.1/PAPER_C_EXACT_TRIOCTAGON_GEOMETRY_PUBLICATION_v1.0.1.md#L137)
and [Atlas 03 §§5–6](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_03_folded_geometry/TRIOCTAGON_ATLAS_03_FOLDED_GEOMETRY_SOURCE_PACKET_v0.1.md#L210).
The proofs use two alternative arguments so the topology and symmetry
conclusions can be checked directly on the actual embedded set.

## The three closed octagons

[Embedding.lean](TriOctagon/Embedding.lean) defines `surface` as the union of the
three finite panels. Horizontal barycentric coordinates sum to one.
Panel p has coordinate p equal to zero and the other two equal to 1/2 ± u.
`surface_spec` characterizes membership by a minimum coordinate of zero and
an absolute height at most

    min(1/2, 1 + side/2 − maximum coordinate).

`seam_iff` identifies the entire intersection of consecutive panels as their
shared vertical segment. Every pair is consecutive in one cyclic order.
`only_pairs` excludes triple intersections. `link_intervals` constructs the
polygonal links from actual neighbours and checks one edge at each of the
twelve ordinary corners and two joined edges at each of the six seam ends.
`nonplanar_rims` rules out every nontrivial affine plane through either
nine-vertex loop. The earlier `opposite_seam_orientations` and `two_simple_rims`
supply compatible face orientations and the complete boundary graph.

## A direct homeomorphism

[Annulus.lean](TriOctagon/Annulus.lean) proves
`annulus : (Circle × Set.Icc (−1 : ℝ) 1) ≃ₜ ↥surface`. Send a unit complex
direction from the centroid to the triangle perimeter, then multiply the
vertical coordinate by the local height above. The radial divisor equals
one minus three times the minimum barycentric coordinate and is positive
in every nonzero direction. The height stays positive even at seams.
`cylinder_injective`, `cylinder_surjective` and `cylinder_continuous`
give a homeomorphism by compactness of the cylinder and Hausdorff separation
of the ambient real space. `rim_iff` locates the two cylinder ends.
`surface_compact` and `surface_connected` are explicit consequences.
Orientation here uses the compatible polygon cycles. This argument needs
no general surface classification theorem.

## All Euclidean symmetries

[ShellGroup.lean](TriOctagon/ShellGroup.lean) starts with an arbitrary map of
real three-space preserving all squared Euclidean distances and mapping the
unlabelled surface onto itself. `permutes_faces` recovers the panel action.
Each face centre is a midpoint of any chosen face point and its opposite.
Its image has at least one vanishing barycentric coordinate. Nonnegativity
forces the corresponding coordinate of both images to vanish. Surjectivity
onto the three distinct target centres forces a permutation.

After cancelling that permutation, the remaining map fixes each face
setwise. The three seam intervals fix its vertical sign by their endpoint
distances. `trilateration` proves that distances to three upper and one
lower endpoint determine any ambient point. Thus `classification` gives
exactly a face permutation and one independent height reversal.
`action_compose`, `action_unique`, `symmetryEquiv` and `symmetry_order`
prove the direct-product law and the count 6 × 2 = 12. Theorems
`generator_rotation`, `generator_vertical`, `generator_horizontal` and
`six_face_permutations` identify these operations with the given D₃ₕ generators.

The separate `vertex_symmetry_iff` proves the same group from the eighteen
welded points alone. In this particular embedding every ordinary corner
has a partner across a notch at squared distance side²/2. Every seam
endpoint has all other vertices at least one side away. The resulting
six distinguished points recover the same action by distances. A symmetry
of a different vertex set or a label-preserving group would require its
own argument.
