# Cube geometry · Research 043

Open **Observatory → Cubes** or **Observations → Cube geometry**. The four instruments run locally. They read the centered 18-vertex mesh and the Observatory's scale slider. The slider changes the drawing in both views. Playback uses its own clock and never updates a TORMENT sample, creates a simulation run or couples the two sizes.

[Original review and paper links](../043_Monster_Cube/README.md) · [Contact addendum](../043_Monster_Cube/originals/Research_043_Cube_Contact.pdf) · [Supplied demonstration](../043_Monster_Cube/originals/Research_043_Cube_Contact.html) · [Verification](VALIDATION.md)

## 1 · Nested cubes

**Spin & resize** starts the counter-turn. Press **30°** to pause at the edge transfer, switch to **3D view** and drag. At **60°** the opposite tetrahedron touches. At **120°** the original three corners return in cycled positions. At **360°** each label returns to its original panel-relative position. Positive angles run counterclockwise from above. A common shell turn can still change the world orientation.

![Counter-turn paused at the transfer](CubeTwist.png)

| Placement | Outer circumradius at unit width | What to look for |
|---|---|---|
| [Inside both shells](CubeNested.png) | $s\sqrt3/6$ | Preferred nested placement. The larger sphere touches the smaller shell. |
| One sphere per shell | $\sqrt3/6$ | The spheres touch their own panels. |
| [Spinning contact](CubeContact.png) | $\sqrt6/(8\cos\delta)$ | The straight cube edges stay inside their own three panel half-spaces. |
| [Square on rim](CubeSquare.png) | $1/\sqrt2$ | A real cube with a face normal along the axis. Its side is $\sqrt{2/3}$. The projected corners lie on the rim. |

**[Your drawing](CubeDrawing.png)** places both square guides over the nested diagonal pair. The red rim goes through the three shell tips. The size inferred for the square comes from the addendum. The face-on cube and the diagonal cube are different placements. In each fit the orange radius is $s$ times the blue one. The inner scale starts at 0.84 and can be adjusted from 0.50 to 0.99. Cross-layer overlap is allowed outside the nested fit.

### The contact law and the optional counter-turn

The right-handed basis has columns $\sqrt{2/3}\,n_j+z/\sqrt3$ using the ordered outward normals from the actual panels. The axial camera adds 60° so the normals point to 210°, 330° and 90° as in the addendum. The relative angle $\theta$ rotates the original labelled unit vertices around 0–7. Only the size calculation wraps it.

$$
\delta=\theta-60^\circ\left\lfloor\frac{\theta+30^\circ}{60^\circ}\right\rfloor,\qquad
q=\sec\delta,\qquad \frac{r}{w}=\frac{\sqrt6}{8}q.
$$

The curve shows $q$ relative to the initial ratio. **Still shells** and **Cubes only** reproduce the addendum. At 30° the cube grows by 15.47% with fixed panels. The other resize options are display choices introduced for the clock. For a layer of initial width $w_0$ the viewer uses $w=w_0q^{-f}$, with $f=0,1/2,1$ for cubes only, both, or shells only. Sharing the size change multiplies the shell width by 0.93060 and the cube radius by 1.07457 at the transfer.

**Counter-turn** divides a change of relative angle equally between opposed turns. **Turn together** holds the relative angle fixed. The optional **Ease turns** timing uses $\theta=p+(30/\pi)\sin(\pi p/30)$ in degrees with a uniformly advancing phase $p$. The speed selector then gives the average rate. This slows the turn at each edge handoff while retaining the same radius law. The animation is a geometric construction, with no inferred physical torque or oscillation frequency.

### Why the contacts lie inside the finite octagons

For a panel width $w$ let $d=w\sqrt3/6$. The six off-axis corners project to a hexagon. The extreme projection along a panel normal is $(2\sqrt2/3)r\cos\delta=d$. In panel coordinates each contacting corner has

$$
|u|=d|\tan\delta|\leq w/6,\qquad
|z|=r/3\leq w\sqrt2/12.
$$

Both coordinates are inside the central square of half-width $w(\sqrt2-1)/2$ in the regular octagon. At a tie the two extreme corners differ in one bit, so they span a cube edge. Convexity puts the entire edge inside the polygon. The software independently measures inward distances against the eight actual side lines of each panel. The smallest measured side margin per unit width was 0.2988155365.

| Relative turn | Contacts in panel order | Radius at width 1 |
|---|---|---|
| 0° | 6, 5, 3 | 0.306186 |
| 30° | 6–2, 5–4, 3–1 | 0.353553 |
| 60° | 2, 4, 1 | 0.306186 |
| 120° | 3, 6, 5 | 0.306186 |

## 2 · Sphere & arcs

[Select a flag](CubeArcs.png) by number or by clicking a curve. **Follow partner** reverses its endpoints on the other circle. **Same start** cycles the three flags leaving a vertex. For example, 0 goes from 0 to 2 and 18 comes back. The 24 directed arcs form six circles and twelve lenses. Each Gray slot is a historical label on the fold. The current angle is a separate measurement.

[Inspect the pink crossings](CubeCuts.png) with **Spinning contact** and **Arcs** at 15°. For a unit cube axis $e$ let $a=|n\cdot e|$. The maximum projection of the two corresponding circles is

$$
r\left(a/\sqrt3+\sqrt{2/3}\sqrt{1-a^2}\right).
$$

The maximum over the three axes exceeds the panel distance by 0.01171 to 0.05979 per unit width across the sampled contact sweep. At any plane crossing, the distance from the panel center is $\sqrt{r^2-d^2}\le w/\sqrt{24}$, strictly inside the octagon's inradius $w/2$. Thus the arcs really do reach the finite panels. For each quarter-circle the code solves the plane equation in sine and cosine and checks the polygon. Pink dots indicate additional crossings away from wire contacts. Pink sections are drawn with 48 segments per arc. At a 30° handoff, an arc can bow beyond a panel with both endpoints on it and no extra crossing dots.

## 3 · Channel symmetry

[Compare transformed labels](CubeChannels.png) on the original graph. The viewer enumerates the two unmarked star/path word sets, with 4,096 words per hand and 1,024 common words. A block exchange preserves each word set and moves every labelled reverse pair. Cycling both blocks and vertex bits preserves the twelve reverse pairs. Mirroring both under the fixed outward convention swaps the two hands. Each action preserves all 24 same-start links. The comparison uses the local graph from Papers I and III. The full algebra and the binary actions in Paper IV are outside this observer.

## 4 · Boundary lab

[Select a cell](CubeBoundary.png), change its hand or reconnect its ports along a different diagonal. This is Paper II's adjacent open box of eight cells. The two concentric display layers have no role in this calculation.

The viewer solves the 192-bit system over the binary field, imposing local membership and 48 seam equalities. Fixing all 96 exterior bits to zero gives a basis for hidden solutions. The pattern slider enumerates the combinations of that basis. Every pattern shown satisfies the matching constraints. The displayed dimensions count independent bits.

With all cells positive and all diagonals 0–7, the normal and reconnected boxes have 2 and 32 internal completions respectively for each attainable exterior in their own model. Both exterior spaces have dimension 48. Projecting each full solution basis onto the common labelled exterior gives a combined span of dimension 54, hence intersection dimension $48+48-54=42$. This measures static ambiguity. Persistence would require an evolution law.

**Export JSON** pauses the view and saves the settings and calculation locally. Coordinates use the shell frame before the common turn. Boundary exports use eight 24-bit integers with slot $8j+v$ in bit order starting at zero. No export changes the saved experiment.
