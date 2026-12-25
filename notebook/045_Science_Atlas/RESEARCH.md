# Research 045 · Geometry, clocks and the folded state

All seven branches of [research at the selected revision](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research) enter this comparison. The interactive calculations are in [atlas-research.js](../TriOcta_Lab/web/atlas-research.js). The [mesh builder](build_atlas.py) reads the signed face lists and original oriented edge records from pinned Git objects. The [tests](../TriOcta_Lab/tests/atlas_checks.mjs) include a separate intersection of the triangle edges with the slicing plane. The local deductions below are consequences of the specified models, with no priority claim.

## 1. A signed crystal and the cube

[Host registration](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/twisted_hex_crystal_registration_v0.1/CRYSTAL_HOST_REGISTRATION_REPORT.md) distinguishes the original intersecting face list, the intended contacts and a proposed open annulus. The viewer uses the latter. Keep the [signed family](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/twisted_hex_crystal_registration_v0.1/family_analysis/SIGNED_FAMILY_IDENTITIES.md) in centred Paper C coordinates, with physical panel width \(w=1\). Let \(r=\sqrt3/6,\ a=(1-1/\sqrt2)/2,\ h=(\sqrt2-1)/2\). The signed offset satisfies \(|t|\le h\). Canonical lengths in the older construction are twice these lengths.

The upper points use radii \(a,r\). The lower horizontal coordinates are transformed by \(A=I-(t/r)J\), where J turns a vector counterclockwise by 90°. Thus \(A^TA=(1+(t/r)^2)I\). The footprint gain is \(\sec\delta\), where \(\delta=\arctan(|t|/r)\). Actual rotation is opposite the sign of t. Reflection permutes ring indices and the triangle connectivity. The [zero-state analysis](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/twisted_hex_crystal_registration_v0.1/family_analysis/ZERO_STATE_ANALYSIS.md) finds an achiral vertex set with two chiral meshes at zero. Their face lists remain separately selectable.

### Local deduction · A squared difference that survives the twist

Take a band section at depth \(0\le l\le1\), with \(z=h(1-2l)\). Put \(q=|t|/r\) and \(\sigma=\pm1\) for the hand. Relative to each upper vertex direction the two actual orbit factors are

\[
 C_m=(1-l)+l e^{i\sigma m\pi/3}(1-i\sigma q),\quad m=1,2.
\]

The S and D radii are \(a|C_1|,a|C_2|\). Each squared modulus contains \((1-l)^2+l^2(1+q^2)\) plus \(2l(1-l)(\cos(m\pi/3)+q\sin(m\pi/3))\). The sine terms cancel in the difference. The cosines differ by one. Hence

\[
 \boxed{\frac{R_S^2-R_D^2}{a^2}=2l(1-l)=\tfrac12[1-(z/h)^2].}
\]

The two individual radii move. Their squared gap determines the **absolute** section height at known scale. It loses the side of the midplane, the twist and the hand. At the midpoint the normalized gap is 1/2, including at nonzero twist. The formula concerns the central triangular band only. In **Fixed gap**, vary depth and then sweep twist. Either hand gives the same curve.

### Local deduction · Two different reasons for 30°

The reference joining equal indices has multiplier \(1-i\sigma lq\). Subtracting its squared modulus from \(|C_1|^2\) gives \(l(1-l)(\sqrt3q-1)\). For every interior section the unique equality in the allowed magnitude range is \(q=1/\sqrt3\). At that value \(e^{i\sigma\pi/3}(1-i\sigma q)=1+i\sigma q\). The S orbit and reference have opposite angular offsets relative to each upper direction. Equal radii do not imply coincident points or the existence of equal-index struts. Both end sections give equal radii for all offsets.

This special member is \(|t|=w/6,\ \delta=30°\). In [Research 043](../TriOcta_Lab/web/cube-math.js), hold the panels fixed and turn the cube by \(+\delta\). The contact gain is the secant of the angular distance to a multiple of 60°. It equals the crystal gain on \([0°,30°]\) and peaks at \(2/\sqrt3\). Above 30° the cube changes support. At the crystal edge end, \(\delta\approx35.65713°\), the two gains are about 1.09758 and 1.23074 respectively. Synchronizing the two angular parameters is an explicit comparison choice.

At the tie the cube's six off-axis projections have radius \(w/3\). Each contact edge projects to endpoints \(r_w n\pm (w/6)Jn\), with \(r_w=w\sqrt3/6\) and n the panel's outward unit normal. These are precisely the two crystal hands' lower apex projections. In Lab panel order A, B, C, crystal indices are 2, 0, 1.

| Hand at positive cube turn | Projected cube vertices | Cube height | Crystal height |
|---|---|---|---|
| Positive | 2, 4, 1 | \(+w\sqrt2/12\) | \(-w/2\) |
| Negative | 6, 5, 3 | \(-w\sqrt2/12\) | \(-w/2\) |

These are the two opposing tetrahedral faces. The six projections agree to \(1.25\times10^{-16}\) panel widths in the numerical check. The two nonzero height gaps are about 0.618 and 0.382 widths. No 3D collision, portal, energy transfer or time law follows. Applying the same similarity to both objects carries the result to the smaller copy. At width 0.84 the offset is 0.14. The displayed comparison uses width one.

[Other selection criteria](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/twisted_hex_crystal_registration_v0.1/family_analysis/SPECIAL_MEMBER_SEARCH.md) select different members. The area minimum near 0.0269342, the angular equality near 0.0254330, the strut equality near 0.1977975 and the octagonal half-angle at \(r(\sqrt2-1)\) remain distinct. [Axial stacking](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/twisted_hex_crystal_registration_v0.1/family_analysis/STACKING_EXPLORATION.md) at the specified unit pitch cannot close the tip gap for nonzero offset. The upper and lower tip radii squared differ by \(t^2\). None of these observations selects a physical crystal.

## 2. Spherical extensions

The [Boundary 10–12 chain](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/spherical_edge_extensions/README.md) progresses from the fixed frame through branch coincidences to termination and convexity. The [final report](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/spherical_edge_extensions/accepted/boundary12/BOUNDARY12_REPORT.md) distinguishes an original edge, its supporting line, a split spatial graph and a filled convex hull. With panel width one, \(q_e^\pm=m_e\pm t u_e,\ R^2=1/3+t^2,\ C=2t,\ \ell=t-h\). This t measures distance from an edge midpoint. It is unrelated to crystal offset or elapsed time.

| Explicit event | Chord C | Extension per end ℓ | Graph V, E, cycle rank | Hull V, E, F |
|---|---|---|---|---|
| Original | √2 − 1 | 0 | 18, 21, 4 | 18, 27, 11 |
| A | 1 | \(1-1/\sqrt2\) | 36, 63, 28 | 18, 48, 32 |
| B | 1 + √2 | 1 | 54, 105, 52 | 18, 36, 20 |

Each of the three outer layers groups 42 labels into 12 doubles and 6 triples. Each later event adds 18 nodes and 42 segments, increasing connected cycle rank by 24. Inner meetings continue to count as split vertices. The viewer preserves all signs and IDs in JSON. Free extension avoids the prototype's [lower-bound inversion roundoff](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/spherical_edge_extensions/viewer/KNOWN_LIMITATIONS.md) by taking nonnegative ℓ directly. The Original preset starts at h exactly. Free numeric states have no exact token, even at the same numerical position as B. The seven fixed comparisons include two scalar assignments. Neither 10 nor πeφ supplies a physical wall.

## 3. Geometry to state, then transport

The [first bridge](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/top_to_recursive_bridge/TOP_TO_RECURSIVE_BRIDGE_DERIVATION.md) gives the unweighted face graph \(L_3=-3P_\perp\). This is the same balanced/transverse decomposition used by the earlier half-turn comparison. A real balanced line plus a transverse plane supplies only one complex transverse line. Three separate complex coordinates require a further choice. The [interface register](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/top_to_recursive_bridge/UNRESOLVED_INTERFACE_ASSUMPTIONS.md) records the missing premises.

The [folded face attachment](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/folded_face_state/FOLDED_FACE_STATE_ATTACHMENT_v0.1.md) adopts three tangent planes with \(t_i=e_z\times n_i\). The ordered basis \((t_i,e_z)\) gives \(D_i(x+iy)=xt_i+ye_z\). It inverts the encoder on tangent vectors. An arbitrary ambient vector loses its normal component. Matching the frames transports coordinates without a phase offset. The displayed oriented 3D products independently reproduce \(A_{ij}=\Im(\bar\Omega_i\Omega_j)\) and \(Z=(A_{BC},A_{CA},A_{AB})\).

A spatial operation G with slot permutation P gives \(Z'=\det(G)\det(P)PZ\). Vertical reflection conjugates, negates and swaps A,C, so the signs cancel. Swapping labels alone gives \(-PZ\). The visualization can also rotate all three complex coefficients together. Z stays fixed while the arrows move. Collinear coefficients can erase all areas. The earlier geometric triad views and this adopted frame are representations, with no new native degrees of freedom.

## 4. Two phase bridges

[Phase Bridge II](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/phase_bridge_II/PHASE_BRIDGE_II_CODEX_REVIEW.md) corrects the Hamiltonian sign and separates the continuous parent from a finite update. With \(\iota_X\sigma=dH,\ \sigma=dI\wedge d\phi\), the angular derivative is \(-H_I\). Synchronization after an amplitude stage cannot produce a missing free phase rate at first order. A rotating frame or a new phase step must be declared. The graph centralizer alone does not determine the symmetry of the entrywise cubic, unequal coefficients, or the phase rule at a zero channel.

For [Phase Bridge III §2](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/phase_bridge_III/PHASE_BRIDGE_III_ACCEPTED_RESULTS.md#L38), take the explicit linear clock \(v=1+\kappa\rho>0\) over the displayed range. It is a test choice. The continuous field has \(\dot\rho=\nu(1-\rho)\sin(E_0+A\sin\phi)\). Integrate \(F'=v/(1-\rho)\) from zero to obtain \(F=-(1+\kappa)\log(1-\rho)-\kappa\rho\). Each completed turn translates F by \(m=2\pi\nu\sin E_0 J_0(A)\). The power series for the angular mean and the numerical quadrature provide independent calculations.

**Early exit and Rescue** hold \(\rho_0=0.21,\phi_0=\pi,E_0=0.2,A=1.4,\nu=0.2\) fixed. The drift is +0.1415183534 for both. The minimum of the extended first-turn primitive is −0.1346885452 at κ=0 and +0.0710901229 at κ=8. Only the latter completes the first turn in the open strip. The plot stops at the first lower exit. The sign test evaluates stationary phases as well as sampled points. Quadrature and finite precision limit decisions extremely close to the threshold. The historical discrete warp in Recursive time is a different experiment.

**Local clock stability** uses [§§4–5](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/phase_bridge_III/PHASE_BRIDGE_III_ACCEPTED_RESULTS.md#L116) with ε=1, equal wells, \(r^2=k-3g>0\), and common affine clock slope α. Put \(a=-2r^2+3g/2,\ d=3g/2-9K,\ \tau=a+d,\ D=ad-9g^2/4\). The two conjugate quadratics have product \((\lambda^2-\tau\lambda+D)^2+(3gr^2\alpha/2)^2\). A stable-to-unstable threshold requires τ<0 and D>0. For k=6, g=K=1, the crossing is at \(|\alpha|=4\sqrt{14}\) with \(|\omega|=3\sqrt{14}/2\). The UI withholds this criterion outside its domain. Nonlinear criticality and the global attractor set remain unresolved.

## 5. Mathematical atlas and duplication

The [nine existing source packets](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/README.md) and two supplements are a derivation layer over the same papers. Their 75-row ledger evaluates coverage within its selected kernel. It supplies neither an external validation nor a statement about completeness of the physical theory.

| Source group | Disposition in the Lab |
|---|---|
| 01, 02 and supplement A | Complex ordering, the zero convention, periodic pullback and divisor hypotheses inform [Cycle cover](COVER.md), Turning and Alternating branch. The exceptional invariant image (3,2) has no general Laplacian intertwining. |
| 03, 04 | Same folded coordinates as the cube. Signed areas and frame checks are visible in Face transport. |
| 05, 06 | Reference scaffold, channel signs, cubic readouts and display coordinates remain distinct. A picture of Ω on an actual material shell would need another law. |
| 07, 08 | Diagnostics, lens and signed SRG handoff retain their staged interpretation. The old Windows access-violation messages remain documented as open runtime caveats. |
| 09 | In the named ε=.05, g=.2, k∈[0,8], radius-3 profile the sharp component bound is \(6/5+4\sqrt{15}/9<3\). This controls one step and hence invariance under repetition. It cannot establish attraction or machine-arithmetic safety. |
| Supplement F | Local transverse spectra, jet and limiting response arguments have additional chart, analytic and interchange hypotheses. Finite branch plots do not transfer those hypotheses to other parameter families. |

The [historical correction queue](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_01_complex_triad/TRIOCTAGON_RESEARCH_CORRECTION_QUEUE_v0.1.md) records that the printed reciprocal difference scales with degree −1. A common-scale ratio can be invariant. The historical Fibonacci and third-harmonic explanations require their own support. The provenance of the original harmonic choice and a causal link from historical D24 motifs to the present covering remain open.
