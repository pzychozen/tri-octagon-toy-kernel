# Paired measurement triangles and normal crossings

[PairedGap.lean](TriOctagon/PairedGap.lean) · [Circle family](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/PAIRED_GAP_GEOMETRY_OBSERVATION/publication/v0.1.1/geometry.tex#L78) · [Whole-circle clearance](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/PAIRED_GAP_GEOMETRY_OBSERVATION/publication/v0.1.1/geometry.tex#L106)

The file works in `TriOctagon.PairedGap`. Width is one. Each pair uses the negative normal of the opposite panel as its outward radial direction. Panel indices 1, 2, 0 therefore correspond to the article’s pair indices 0, 1, 2 respectively. The two sign choices select the top and bottom measurement triangles. The chosen circles are static constructions.

## PAIR-I-01

`median_unique` characterizes all candidates by the centre coordinates $(B,Z)$ in the affine median plane and a positive radius. The conditions are equal-radius incidence at both selected points and orthogonality of each contact radius to its prescribed normal. These equations are equivalent to $(B,Z,ρ)=(K,0,R)$ for the exact article constants. This is a uniqueness result within the prescribed family.

`trace_iff` identifies the full parametrized circle with its radial-height equation. `median_interior` gives strict finite-triangle coordinates. `crossings` proves that intersection with a matching triangle is the singleton prescribed contact and intersection with a nonmatching triangle is empty. `patch_plane` and `outward_unit` identify the oriented unit normal. `crossing_tangent` differentiates the actual path at each contact, giving velocity $-σR n^σ$. `transverse` proves that its normal component is nonzero.

## PAIR-I-02

`clear_surface` excludes every point of the folded filled panels. The opposite panel is behind the positive radial ray. For either adjacent panel, its supporting plane forces the seam radius. `seam_clearance` places both circle points at that radius strictly above or below even the full vertical range of a panel. The proof uses exact radical inequalities.

`pairwise_clearance` bounds every Euclidean distance between points on distinct selected circles below by the positive number $\sqrt3(K-R)$. `plane_obstruction` shows that any affine plane equation holding on all six selected contacts must have zero normal. No additional trajectory, carrier thickness or shell material is inferred.
