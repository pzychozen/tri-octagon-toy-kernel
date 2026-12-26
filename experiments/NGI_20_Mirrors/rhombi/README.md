# Twelve rhombi and twelve spherical lenses

**At 30° the outer rhombus sits flat on its octagon. The two rims of the corresponding inner lens cross the same octagon at four points when the inner scale is 0.84.** Reducing the scale to 0.82 takes away those four rim crossings. A small closed circle of intersection still exists in the curved interior of the lens.

The [043 attachment](../../../notebook/043_Monster_Cube/README.md) supplies the cube axes, handedness, sphere, caps and flags. The [043 × 044 gate](../../../notebook/043_Monster_Cube/inner_gate/README.md) measures the **inner boundary arcs** against the finite outer panels. Counting the whole spherical patch is an additional measurement. Adding the rhombi as an overlay changes no crossing, motion, launch or native state.

## The actual fit

Use unit outer width, panel distance $d=\sqrt3/6$, cube circumradius $r$ and half-edge $a=r/\sqrt3$. In the rotated 043 cube frame take the eight sign triples times $a$ and add six points $\pm2a e_i$. Each cube edge keeps two signs fixed and joins the opposite short corners of one rhombus. The two fixed signed axes supply the long corners. The diagonals are $2a$ and $2\sqrt2 a$. The 12 faces share 24 new edges.

A horizontal unit normal $n$ has zero component sum in these coordinates because the vertical is $(1,1,1)/\sqrt3$. Its largest absolute component equals the sum of the other two. The cube support $a\sum_i |n_i|$ and the axial support $2a\max_i |n_i|$ therefore agree in every horizontal direction.

* In an orthographic top view the six tips project onto six noncentral cube corners. Six rhombic edges collapse to points, six trace the radial segments once and twelve trace the six outer segments twice. Their projected union agrees with the cube wires. Depths and edge identities differ.
* Under the contact fit $r=(\sqrt6/8)\sec\delta$, where $\delta$ is the distance to the nearest multiple of 60°. The common support is $d$ against each panel. Away from 30° modulo 60° the extreme cube corner and extreme tip differ by $\pm a(1,1,1)$, giving a vertical edge. At 30° the normal has one zero component. A second corner and tip tie, producing a centered rhombus per panel. Each covers $(2+\sqrt2)/24\approx14.23\%$ of its octagon. The aligned face labels cycle with further turns.
* All vertices lie within radius $2a\le1/\sqrt6$. Every intersection with a panel plane is therefore within $\sqrt{1/6-d^2}=d$ of the panel center, inside its inradius $1/2$. The bound includes full face interiors and curved lens intersections. Rescaling the whole assembly multiplies lengths and areas by the scale and its square.
* The proportional inner rhombus stays at signed gap $(s-1)d$ from the outer panel under this fit. The ordinary 043 nested placement uses a different outer radius $sd$. Even the outer rhombi then clear the **inner** planes by at least $sd(1-2\sqrt2/3)$, about 0.01387 at $s=0.84$.

## What the extra area does

At 30°, panel 0 uses edge 2–6 and tips $+X,-Y$. Let $a=s/\sqrt{24}$ now denote the inner cube half-edge at this turn. The two-cap lens is $x\ge a,\ y\le-a$ on the sphere of radius $\sqrt3 a$. With $X=(x+y)/\sqrt2$ in the panel direction and $z$ along the edge, the orthographic lens footprint on its own rhombus satisfies

$$
|X|\le\frac{\sqrt{2a^2-z^2}-a}{\sqrt2},\quad |z|\le a .
$$

This lies inside the rhombus $|X|/\sqrt2+|z|\le a$ and meets its perimeter only at the two short corners. Integrating the width gives area $\sqrt2 a^2(\pi/2-1)$, or $(\pi-2)/4\approx28.54\%$ of the flat rhombus. This projected area is independent of scale as a fraction. In 3D the lens bulges away from the face. On the outer copy at full alignment all its points except the two short corners lie beyond the panel plane.

For the inner copy, slicing the sphere at $(x-y)/\sqrt2=d$ and imposing both cap inequalities gives exactly

$$
X^2+z^2=s^2/8-1/12,\qquad |X|\le (1-s)d .
$$

The first tangency occurs at $s=\sqrt{2/3}\approx0.816497$. Above this, a circle lies wholly inside the lens until the strip bounds touch it at $s=2(\sqrt2-1)\approx0.828427$. Above that second threshold and below 1, two circular arcs remain in the slice, ending at the four rim intersections. Strict crossing excludes tangency in both measurements.

## Away from alignment

On $0°\le\delta\le30°$, multiply the absolute normal components by the outer contact radius. Up to ordering, they are $(1,1-t,t)/4$ with $t=(1-\sqrt3\tan\delta)/2$. Maximizing projection over each closed lens requires testing its two rim arcs and the sphere's supporting point. The latter belongs to a lens exactly when the second largest normal component is at least $1/\sqrt3$. Equivalently $t^2-4t+1\ge0$, or $\delta\ge15°$. Consequently the maximum gap over all filled lenses equals the existing maximum arc gap up to 15° and $s(\sqrt6/8)\sec\delta-d$ from 15° to 30°.

Between the first tangency and $s=(1+\sqrt3)/3$, entry is at $\delta=\arccos(3s/\sqrt8)$. Larger scales share the original rim entry. The binary windows first widen and eventually agree again. Durations below assume uniform angular speed.

| Inner scale | Rim entry | Filled entry | Rim duty | Filled duty |
|---|---:|---:|---:|---:|
| 0.78 | closed | closed | 0% | 0% |
| 0.82 | closed | 29.5714° | 0% | 1.429% |
| 0.84 | 28.2800° | 27.0066° | 5.733% | 9.978% |
| 0.97 | always | always | 100% | 100% |

At 0.84, panel 0 sees flag 2 at 28.5°, both 2 and 14 at 30°, then only 14 at 31.5°. They belong to **one lens**. At 0.99 and 9.23152°, three positive flags 2, 6 and 14 belong to only two lenses, edges 2–6 and 4–6. Even the wider 0.84 patch window will give the same sampled results as the rim on a grid hitting only 0° and 30° modulo 60°. A shifted grid or a finer scan separates them.

## Verification

From this folder in a Conda-enabled Command Prompt run the following.

~~~cmd
conda activate torment
node audit.mjs
~~~

The [audit](audit.mjs) uses the local geometry.json, cube-math.js and inner-gate.js. It checked 10,800 panel poses on a 0.1° grid, including 18 full faces and 10,782 vertical edges. The smallest sampled finite margin was 0.215482 of outer panel width. Further checks use 23,760 combinations of scale, panel and turn and 101 projections per directed arc. [Recorded cases and sweep](checks.json) are reproducible with the same Node runtime. The regular turn, proportional scales, diagonal-axis placement and original contact law are essential premises.
