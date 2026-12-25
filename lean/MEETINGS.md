# Exact meetings and zero-state symmetries

Run `lake build TriOctagon.Rays TriOctagon.CrystalGroup` from the `lean` directory.

## Three and only three finite exit events

[Meetings.lean](TriOctagon/Meetings.lean) · [Spherical Edge Extensions, explicit families and event theorem](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPHERICAL_EDGE_EXTENSIONS/publication/v0.1/SPHERICAL_EDGE_EXTENSIONS_v0.1.tex#L154)

The parameter in **TriOctagon.Meetings** is $T=2t/w$, twice the physical supporting-line offset per panel width. Each of three [folded panels](TriOctagon/Shell.lean) owns its right seam. In local half-width coordinates its seven horizontal coordinates are

$$
1,\ \pm T,\ \pm(1+T)/\sqrt2,\ \pm(1-T)/\sqrt2.
$$

Their paired height magnitudes, with both signs taken, are $T,1,(1-T)/\sqrt2,(1+T)/\sqrt2$ for the four respective groups. A signed magnitude can be negative. Keeping the sign label distinguishes coincident exits. This reindexes the publication's explicit branch formulas. `common_radius` proves that all 42 points have squared radius $1/3+(T/2)^2$ in the width-one frame. `radius_injective` and `physical_offsets` connect the parameter classification to the three [physical offsets](TriOctagon/Boundary.lean).

`chart_unique` proves that two panel charts cannot represent the same point once left seams have been assigned to the preceding panel. Away from the three events, separating the four squared coordinates and then their signs proves injectivity. At an event, `factorization` maps all labels to explicit sites. `sites_distinct` verifies those sites in ambient space.

| Admitted parameter | Positions | Multiplicities |
|---|---|---|
| $T=\sqrt2-1,1,\sqrt2+1$ | 18 at each event | Six triples and twelve doubles |
| Every other $T\ge\sqrt2-1$ | 42 | All single |

`exactly_three`, `event_counts` and `position_multiplicity` certify these counts. The finite checks count labels in the proved quotient. They require no sampling of the continuous radius.

[Rays.lean](TriOctagon/Rays.lean) proves the [order along every original ray](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPHERICAL_EDGE_EXTENSIONS/publication/v0.1/SPHERICAL_EDGE_EXTENSIONS_v0.1.tex#L278). The second line can be approached from either direction. After excluding the same geometric line, `later_iff` leaves exactly the two later intersections on each outward ray. Thus `first_last` certifies A as the first and B as the last finite meeting.

## Which symmetries survive the face lists?

[CrystalGroup.lean](TriOctagon/CrystalGroup.lean) · [Signed coordinates](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/twisted_hex_crystal_registration_v0.1/family_analysis/SIGNED_FAMILY_IDENTITIES.md) · [Both triangle lists](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/twisted_hex_crystal_registration_v0.1/family_analysis/SIGNED_AND_SECTION_DATA.json) · [Zero-state analysis](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/twisted_hex_crystal_registration_v0.1/family_analysis/ZERO_STATE_ANALYSIS.md)

**TriOctagon.CrystalGroup** uses the candidate's physical width-one convention. With $q=t/r$, `polar` identifies the lower footprint as a dilation by $\sqrt{1+q^2}$ and a turn by $-\arctan q$. `upper_fixed` and `edge_registration` fix upper registration and give lower apex coordinates $(r,-t,-1/2)$ in the normal, tangent and height frame. The supplied bound on $|t|$ places the lower apex on its finite edge. `signed_reflection` and `mirrored_faces` verify the signed coordinate and list correspondence.

At zero, `full_group` starts with **any** map of the eighteen nodes preserving squared Euclidean distances. Long distances distinguish the apex pairs. Their images force one permutation of the three directions and an optional common reversal of height. Distances to the six apices then determine every ring node. `distinct_motions` and `bijective` verify that these twelve actions are distinct permutations.

`complex_group` and `group_sizes` restrict the twelve $D_{3h}$ actions to the six $D_3$ actions preserving each unoriented face complex. A horizontal mirror must accompany a height reversal. `different_complexes` exhibits facet $\{0,1,8\}$ in only one list. The proof concerns the embedded vertex set and its triangle incidences. Questions about the unlabelled union of filled surfaces, intersection tests and physical realization are separate.
