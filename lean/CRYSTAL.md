# Crystal, sphere, gate and panel readout

These proofs use real or complex arithmetic. The geometry is static. The last experiment adds an observational rule for two independent face amplitudes. None of the definitions advances a trajectory.

Run this command from the `lean` directory to check all three modules.

~~~text
lake build TriOctagon.Crystal TriOctagon.Boundary TriOctagon.Panel
~~~

## Signed crystal and contact cube

[Crystal.lean](TriOctagon/Crystal.lean) · [Research 045 §§1–2](../notebook/045_Science_Atlas/RESEARCH.md) · [Signed family](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/twisted_hex_crystal_registration_v0.1/family_analysis/SIGNED_FAMILY_IDENTITIES.md) · [Cube frame and labels](../notebook/TriOcta_Lab/web/cube-math.js)

In **TriOctagon.Crystal**, $w$ is physical panel width, $r=w\sqrt3/6$, $q=|t|/r$ and $l$ is depth from upper to lower ring. The two hands use opposite signs in the imaginary coordinate. The central band joins signed steps 1 and 2. The real pairs in `sliceFactor` are coordinates relative to each upper radial direction.

| Theorems | Result |
|---|---|
| `twist_gain`, `reflect_twist` | The map $I-qJ$ scales squared radii by $1+q^2$. Reflection reverses the offset. |
| `squared_gap`, `gap_height`, `gap_ambiguity` | The squared radius difference is $2a^2 l(1-l)$. Two normalized gaps agree exactly when the depths agree or sum to one, even across different hands and twists. |
| `equal_radius_iff`, `equal_radius_interior`, `handoff_in_domain` | S and the equal-index reference have equal radius throughout the boundary sections. In every interior section and for positive width this occurs exactly at $\lvert t\rvert=w/6$, strictly inside the allowed range. |
| `handoff_ratio`, `handoff_conjugacy`, `handoff_gain` | At this offset $q=\sqrt3/3$. The S and reference factors are complex conjugates. Their angular offsets have opposite signs. |
| `contact_radius`, `column_weights`, `projected_registration_iff`, `contact_radius_sq` | For the fixed positive 30° cube turn and its specified gain, each horizontal basis coefficient is $w/6$. The labelled projections agree precisely at the signed offset and have radius $w/3$ for positive width. |
| `contact_parity`, `opposite_labels`, `opposite_signs`, `registration_height`, `height_separation` | In panel order A, B, C the positive hand meets labels 2, 4, 1 in projection and the negative hand meets 6, 5, 3. Central inversion pairs labels across consecutive panels. Both cube heights $\pm w\sqrt2/12$ are strictly above the lower crystal height $-w/2$. |

The calculation starts from the declared band interpolation, the three normal vectors, the 30° rotation matrix and the cube contact gain at that angle. Mesh topology, continuous rotation and any physical interaction lie outside these statements.

## Spherical edge extensions

[Boundary.lean](TriOctagon/Boundary.lean) · [Boundary 12 report](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/spherical_edge_extensions/accepted/boundary12/BOUNDARY12_REPORT.md) · [Atlas calculations](../notebook/TriOcta_Lab/web/atlas-research.js)

In **TriOctagon.Boundary**, $t$ measures distance along a supporting line. `Frame` requires $\|p\|^2=w^2/3$, $\|d\|^2=1$ and $p\cdot d=0$ at the midpoint. `radial_section` gives $\|p+td\|^2=w^2/3+t^2$. `line_distance` and `lengths` give chord $2t$ and each extension $t-(\sqrt2-1)w/2$ when $t$ is nonnegative and at least the half edge.

`event_order`, `event_A_lengths` and `event_B_lengths` check the order, lengths and squared radii. The chord equals one width at A. Each extension equals one width at B. These results apply to every line satisfying the stated premises. The finite line census, graph subdivisions and convex hull counts are separate questions.

## Strict gate crossings

[Boundary.lean](TriOctagon/Boundary.lean) · [Inner arc derivation](../notebook/043_Monster_Cube/inner_gate/README.md) · [Finite panel implementation](../notebook/TriOcta_Lab/web/inner-gate.js)

In **TriOctagon.Gate**, $t=(1-\sqrt3\tan|\delta|)/2$ is the reduced sector coordinate. The proofs take the three support formulas and $0\le t\le 1/2$ as their starting point. A support $F_i$ crosses at scale $s$ precisely when $sF_i>2$. Each result below is an equivalence for $s\ge0$.

| Theorem | Condition | Exact scale test |
|---|---|---|
| `first_crossing` | Some sector position has a crossing | $s>2(\sqrt2-1)$ |
| `full_crossing` | Every sector position has a crossing | $s>4/(1+\sqrt{10})$ |
| `triple_crossing` | Some sector position has three crossings | $s>2(3+\sqrt2)/9$ |

`triple_tangency` checks the threshold itself. At $t_*=(11-6\sqrt2)/7$ the second support crosses while the first and third touch. Physical flag counting in the nested geometry uses $0<s<1$. Deriving the support reduction from the arcs, checking finite octagons and handling numerical tolerances remain separate from these exact comparisons.

## Three-panel late return

[Panel.lean](TriOctagon/Panel.lean) · [042–044 panel experiment](../notebook/042_Portal_Geometry/gated_pair/panels/README.md) · [Experimental reader](../notebook/TriOcta_Lab/web/portal-panel.js)

In **TriOctagon.Interference**, `axis_agreement` connects the [folded tangent frame](TriOctagon/Transport.lean) and crystal normals. `panel_weights` derives $w_k=n_k\overline{n_0}$ in the order $1,(-1+i\sqrt3)/2,(-1-i\sqrt3)/2$. `outward_frames` and `parallel_frames` check the opposite and shared frame factors at these directions.

**The additional rule** registers both faces at the first panel, combines the independent balanced sums $a,b$ coherently and measures $P_k=|a+w_k b|^2/3$. Feeding these particular amplitudes into one detector and broadcasting one scalar are experimental choices. The existing geometry supplies the directions.

- `power_normalization`, `measurement` and `total_power` establish the input scaling, interference term and $\sum P_k=|a|^2+|b|^2$.
- `inversion`, `quadrature` and `inversion_nonzero` give $\sum w_kP_k=a\bar b$ and $\sqrt3(P_1-P_2)/2=\operatorname{Im}(a\bar b)$. The reconstructed complex value is nonzero exactly when both amplitudes are nonzero.
- `same_reading` proves that identical power triples are equivalent to identical total power and identical complex cross term. `common_rotation`, `independent_rotations_total` and `exchange` verify the corresponding controls.
- `single_panel_ambiguity` gives two inputs at each panel with equal measured power and different cross terms. `broadcast_range` and `scalar_reading` show that $\sqrt P/(1+\sqrt P)$ lies in $[0,1)$ and preserves exactly the distinctions visible to that one panel.

A selected panel can distinguish a restricted preparation set while remaining ambiguous for arbitrary inputs. The proofs do not certify a particular reader, rollout, noise margin, floating-point cutoff, or recovery after 4,096 disconnected updates.
