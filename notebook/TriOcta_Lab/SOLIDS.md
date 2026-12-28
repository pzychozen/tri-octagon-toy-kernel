# Five Platonic solids in the folded shell

Open **Solids** in TriOcta Lab, double-click [Start Solids.cmd](Start%20Solids.cmd) or append **#solids** to the running Lab address. This workspace takes its three panels from the Lab and its coordinate axes from [Cube geometry](CUBE.md). Everything here is static geometry. The element names are traditional labels and have no role in the oscillator equations.

## Start with the seams

Select **Tetrahedron → Edge contact at 60°**, then switch between **Top** and **Side**. Each edge of the base spans a different octagonal panel. You see three pink rings even though the panel counts add up to six. Each marked corner belongs to two panels.

![The three lower corners of a unit-edge tetrahedron on the seams of TriOcta Lab’s shell](../../docs/images/solids-seams.png)

In the centered, unit-width shell, the three base corners have the following horizontal coordinates.

$$
(0,1/\sqrt3),\quad (-1/2,-1/(2\sqrt3)),\quad (1/2,-1/(2\sqrt3)).
$$

They share height $-1/(2\sqrt6)$. Their distance above the bottom of each welded seam is

$$
\frac{\sqrt2-1}{2}-\frac{1}{2\sqrt6}\approx 0.002982636.
$$

The apex is at $(0,0,\sqrt6/4)$. Its squared distance to each base corner is $1/3+2/3=1$, and the three base edges also have length one. The apex is higher than the panels, which stop at $z=1/2$. The shell is open at the ends.

## Explore the five constructions

Drag to orbit or use the arrow keys with the canvas focused. Scroll or press **+** and **−** to zoom. **Orbit** moves the camera. **Axial turn** rotates the solid relative to the stationary panels. A 120° turn cyclically permutes the three cube axes. All five vertex sets return to their original locations, although the labels can move.

In **Dual**, click a visible face or step through all faces with the arrows. **Face on** aims the camera along that face’s outward normal. The amber vertices are actual face centers. Neighboring faces supply adjacent vertices of the dual. Its circumradius is the original solid’s inradius.

| Select | Vertices / edges / faces | Dual | What **Construction** shows |
|---|---|---|---|
| Tetrahedron · Fire | 4 / 6 / 4 | Tetrahedron | One tetrahedron uses cube corners 0, 3, 5, 6. Its opposite uses the other four. |
| Cube (hexahedron) · Earth | 8 / 12 / 6 | Octahedron | Splitting the cube corners by the product of their coordinate signs gives the two tetrahedra. |
| Octahedron · Air | 6 / 12 / 8 | Cube | The surrounding cube has the six octahedron tips at its face centers. |
| Icosahedron · Water | 12 / 30 / 20 | Dodecahedron | Three perpendicular golden rectangles supply twelve corners. |
| Dodecahedron · Aether | 20 / 30 / 12 | Icosahedron | At equal circumradius eight of its vertices coincide with the cube’s corners. |

The symbol $\{p,q\}$ gives the number of edges on each face and the number of faces at each vertex. The [Lean proofs](../../lean/PLATONIC.md) explain why only these five count rows satisfy the stated closed-surface assumptions. Those assumptions apply to the solids. The folded shell itself has boundary edges.

## How contact is calculated

The distance from the origin to each panel plane is $d=\sqrt3/6$. **Panel distance** sets the radius to $d$. **Shell vertex radius** matches the shell’s corner radius and permits crossings. **First contact** expands the solid about the origin at a fixed angle until it touches a plane. For rotated unit vertices $v_i$ and outward panel normals $n_j$ the radius is

$$
R=\frac{d}{\max_{i,j} n_j\cdot v_i}.
$$

Each pink marker also passes the eight half-plane tests of the finite panel. A pair of adjacent supporting vertices places a full edge on that panel. The edge presets use the following angles in the Lab’s chosen frame.

| Solid | Axial turn | Circumradius at contact | Distinct touching vertices |
|---|---:|---:|---:|
| Tetrahedron | 60° | $\sqrt6/4$ | 3 |
| Cube | 30° | $1/\sqrt8$ | 6 |
| Octahedron | 30° | $1/\sqrt6$ | 6 |
| Icosahedron | $\delta$ | $\sqrt{\varphi+2}/(2\varphi\sqrt3)$ | 6 |
| Dodecahedron | $\delta$ | $1/(2\varphi)$ | 6 |

### Why the golden solids share an angle

Let $\varphi=(1+\sqrt5)/2$. Before normalization the icosahedron uses $(0,\pm1,\pm\varphi)$ and cyclic permutations. In the rotating cube frame the first panel normal is proportional to $(2,-1-t,-1+t)$ near zero, with $t=\sqrt3\tan\theta$. The dot products for the icosahedron corners $(\varphi,0,-1)$ and $(1,-\varphi,0)$ tie when

$$
2\varphi+1-t=2+\varphi+\varphi t.
$$

For the dodecahedron corners $(1,-1,-1)$ and $(\varphi,-1/\varphi,0)$ the tie is $4=2\varphi+(1+t)/\varphi$. Both give $t=\varphi^{-3}$, hence

$$
\delta=\arctan\left(\frac{1}{\sqrt3\,\varphi^3}\right)\approx 7.76124^\circ.
$$

The other panels follow by the 120° symmetry. Changing the orientation convention would change the quoted angles.

## Reproduce the measurements

**Export JSON** saves the primary and inscribed dual meshes in centered shell coordinates, with zero-based indices and outward face cycles. Primary face $i$ corresponds to dual vertex $i$. Primary edge $j$ corresponds to dual edge $j$. Camera position does not change these data.

From this directory, use a recent Node.js with ES module support. The first two tests need no server.

~~~bat
conda activate torment
node tests/solids-math.mjs
node tests/solids-frame.mjs
~~~

The [mesh tests](tests/solids-math.mjs) check regularity, supporting planes, edge incidence, dihedral angles and the duals. The [placement tests](tests/solids-frame.mjs) compare the archived shell and the original cube code, check the seam heights and test the edge angles on both sides of each tie. These are numerical checks of the implementation.

For an optional Windows browser test, run **Start Solids.cmd**. In a second activated prompt, use the printed address in place of the example below. The test uses Node.js 22.7 or later, a temporary Firefox profile and port 49969.

~~~bat
node tests/solids-browser.mjs http://127.0.0.1:49957/
~~~
