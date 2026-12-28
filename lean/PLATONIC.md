# Why the five Platonic solids have these counts

[Lean source](TriOctagon/Platonic.lean) · [Lab geometry](../notebook/TriOcta_Lab/web/solids-math.js) · [Numerical tests](../notebook/TriOcta_Lab/tests/solids-math.mjs)

## Incidence and duality

Suppose a closed polyhedral mesh has $V$ vertices, $E$ edges and $F$ faces. Every face has $p$ sides and every vertex has degree $q$, both at least three. Assume each edge contributes twice in each count and Euler's sphere identity holds.

$$
pF=2E,\qquad qV=2E,\qquad V+F=E+2.
$$

The theorem `five_rows` proves that the natural numbers satisfying these assumptions are exactly the five rows below. The theorem `dual` exchanges the vertex and face counts and the two incidences.

| Solid | $p$ | $q$ | $V$ | $E$ | $F$ | Dual |
|---|---:|---:|---:|---:|---:|---|
| Tetrahedron | 3 | 3 | 4 | 6 | 4 | Tetrahedron |
| Cube | 4 | 3 | 8 | 12 | 6 | Octahedron |
| Octahedron | 3 | 4 | 6 | 12 | 8 | Cube |
| Icosahedron | 3 | 5 | 12 | 30 | 20 | Dodecahedron |
| Dodecahedron | 5 | 3 | 20 | 30 | 12 | Icosahedron |

For example, six or more sides imply $6F\le2E$ and $3V\le2E$, hence $V+F\le E$. This contradicts Euler's relation. Duality gives the same upper bound on degree. Having both $p$ and $q$ at least four also forces $V+F\le E$. The remaining cases fix the three counts.

The welded Tri-Octagon shell has boundary edges. It does not satisfy the closed-mesh assumptions. The solids in the viewer are separate reference meshes.

## Three solids in one cube frame

The coordinate proofs use the same cube labels as [cube-math.js](../notebook/TriOcta_Lab/web/cube-math.js). Before normalization each bit of the label selects $+1$ or $-1$ on one axis, starting with the least significant bit.

- The four labels with positive sign product are 0, 3, 5 and 6. The opposite corner has the other sign product. Two distinct corners lie in the same tetrahedron exactly when their squared distance is 8.
- The sum of the three remaining corners of either tetrahedron equals the opposite cube corner. Dividing by three places the face center a third of the way from the origin to that opposite corner.
- Each fixed-coordinate cube face has four corners. Their center is the signed unit vector of that axis. These six centers give the octahedral vertex positions.

The Lab normalizes the cube's circumradius to one, scaling these coordinates by $1/\sqrt3$.

## A unit tetrahedron meets all three seams

The [shell proof](TriOctagon/Shell.lean) identifies the panel maps at a $60^\circ$ fold. Subtracting $\sqrt{3}/6$ from their $y$ coordinates places the center of the seam triangle on the vertical axis. Use these four points in that frame.

| Corner | $x$ | $y$ | $z$ | Seam |
|---|---:|---:|---:|---|
| North | $0$ | $\sqrt{3}/3$ | $-\sqrt{6}/12$ | 0–7 |
| West | $-1/2$ | $-\sqrt{3}/6$ | $-\sqrt{6}/12$ | 3–4 |
| East | $1/2$ | $-\sqrt{3}/6$ | $-\sqrt{6}/12$ | 10–11 |
| Apex | $0$ | $0$ | $\sqrt{6}/4$ | Above the rim |

The three base corners sit just inside the lower ends of the seams. Their clearance is $(\sqrt{2}-1)/2-\sqrt{6}/12\approx 0.002983$ in units of panel width. The apex rises above $z=1/2$, so this placement does not fit completely inside the shell.

- `seam_contacts` and `seam_interior` verify the panel coordinates and the strict height bound for each contact.
- `apex_above_rim`, `centered_tetrahedron` and `six_unit_edges` verify the apex height bound, zero centroid and all six squared lengths.

The Lean placement uses exact real coordinates. The JavaScript tests check the generated meshes separately. The formal scope excludes existence and uniqueness of arbitrary regular embeddings, floating-point rendering and kernel dynamics.

Run `lake build TriOctagon.Platonic` from this directory to check this module alone.
