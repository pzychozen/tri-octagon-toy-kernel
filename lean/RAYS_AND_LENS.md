# Ray meetings and the equal-circle lens inverse

These statements concern static Euclidean geometry. The parameter along an extended edge has no interpretation as an evolution step in the native kernel.

## SPHERE-02

[Primary derivation](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPHERICAL_EDGE_EXTENSIONS/publication/v0.1/SPHERICAL_EDGE_EXTENSIONS_v0.1.tex#L278) · [Rays.lean](TriOctagon/Rays.lean) · [Meetings.lean](TriOctagon/Meetings.lean)

In `TriOctagon.Meetings`, `Meets l t` means the point on label `l` at parameter `t` also lies on a **different supporting line**. The second line may use any real parameter. `meeting_parameter` proves the parameters agree up to sign. `same_line` identifies the two descriptions of each line. The event multiplicities and distinctness results then give `ray_catalogue` for every label.

From the starting vertex at normalized parameter `√2 − 1`, `later_iff` restricts all later crossings to `1` and `1 + √2` and proves both occur. `first_last` gives them as the least and greatest later crossings on each ray. `physical_offsets` in Meetings converts the normalized changes into distances.

## LENS-01

[Joint inverse](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/EQUAL_CIRCLE_LENS_GEOMETRY/v0.1.1/manuscript.tex#L159) · [CircleLens.lean](TriOctagon/CircleLens.lean)

In `TriOctagon.CircleLens`, measurements use the paper’s formulas `P = 4rt`, `A = r²(2t − sin(2t))` and centre separation `d = 2r cos t`. Radius is positive and half-angle satisfies `0 < t ≤ π/2`. Those formulas are the starting model. The file does not derive them by integrating a disk intersection.

`quotient` eliminates the radius. `J_derivative` and `h_positive` give `J_increasing` on the entire half-open domain, including coincident disks. `joint_inverse` proves that two admissible solutions with identical measured perimeter and area agree in angle, radius and separation. `rigid_placement` supplies a bijective isometry of the complex plane matching any two ordered centre pairs with that separation. Either labeling works because swapping labels preserves distance.

## LENS-02

[Local sensitivity](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/EQUAL_CIRCLE_LENS_GEOMETRY/v0.1.1/manuscript.tex#L218) · [Endpoint limits](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/EQUAL_CIRCLE_LENS_GEOMETRY/v0.1.1/manuscript.tex#L258)

`jacobian_identity` computes the determinant of the four partial derivatives of the forward map. `jacobian_positive` proves strict positivity in the interior and `endpoint_jacobians` proves singularity at both ends. At tangency every radius gives zero perimeter and area (`tangent_data`). At coincidence the derivative of J vanishes, yet the exact inverse above still applies (`coincident_data`).

For the interior relative angle sensitivity `K = J/(t J′)`, `tangent_condition` proves `K → 1` and `coincidence_condition` proves `ε K(π/2 − ε) → π/4` from positive ε. These are one-sided limits. Values of division by zero at a singular point have no conditioning interpretation. Higher Taylor coefficients, individual absolute error sensitivities and finite-noise behavior remain outside this proof.
