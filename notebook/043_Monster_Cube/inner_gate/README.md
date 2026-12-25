# Inner arcs and the outer panels

[Notebook](../../START_HERE.md) · [Clock guide](../../TriOcta_Lab/HARMONICS.md) · [Panel view](../../TriOcta_Lab/HarmonicGate.png) · [Triple crossing](../../TriOcta_Lab/HarmonicGateTriple.png)

**A binary gate can stay open while the geometry keeps changing.** At scale 0.97 each panel has one or two crossing arcs. At 0.99 each has two or three. Both give an open reading throughout a rotation. Counting the arcs and keeping their identities separates those two cases.

## Sources and observations

The [inner arcs note](Research_043_Inner_Arcs.md), [figure](Research_043_Inner_Arcs.png), [joint note](Research_043_044_Geometric_Gate.md) and [standalone viewer](Research_043_044_Gate_Viewer.html) are the supplied materials. The checks below use TriOcta Lab's three finite octagons and its [043 spinning contact law](../../TriOcta_Lab/CUBE.md). The result on triple crossings extends the supplied two thresholds. All scales here refer to concentric, similarly oriented, proportionally scaled copies. Rotation is prescribed. The native kernel receives no input from this construction.

The inner wire stays inside the outer panels for $0<s<1$. Its maximum signed gap in units of the current outer width $w$ is $(s-1)\sqrt3/6$. For each directed quarter-circle $a$ and each panel $j$ the observer instead computes

$$
g_{ja}=\max_{x\in a}(n_j\cdot x/w)-\sqrt3/6,\qquad C_j=\sum_a [g_{ja}>0],\qquad G_j=[C_j>0].
$$

The implementation maximizes a sinusoid on a closed quarter-circle, solves for both plane intersections and checks all eight sides at each point. Values within $10^{-12}$ of zero are classified as touches. A crossing contributes one arc and two roots. A touch contributes one contact point and zero crossings. The farthest possible root lies within $w/\sqrt{24}$ of the panel center because $r\le w/\sqrt8$. This is less than the panel inradius $w/2$.

| $s$ | Angle | Panel 0 active flags | Touches | Crossing points |
|---|---|---|---|---:|
| 0.78 | 30° | none | none | 0 |
| 0.84 | 28.5° | 2 (−Y) | none | 2 |
| 0.84 | 30° | 2 and 14 | none | 4 |
| 0.84 | 31.5° | 14 (+X) | none | 2 |
| $s_*$ | $\theta_*$ | 2 | 6 and 14 | 2 |
| 0.99 | $\theta_*$ | 2, 6 (−Z) and 14 | none | 6 |

At 28.5° and 31.5° the radius, count and largest gap agree. The labels distinguish the two configurations. A single observation does not determine the direction of travel.

## Three thresholds for the centered geometry

Let $\delta$ be the relative turn wrapped to $[-30°,30°)$ and $t=(1-\sqrt3\tan|\delta|)/2$. The absolute panel-normal components in the cube basis multiplied by the outer radius over $w$ are a permutation of $(1,1-t,t)/4$. Each opposite pair of circles has a preferred sign. The largest gaps from those pairs are $(sF_i-2)/(4\sqrt3)$ with

$$
F_1=1+\sqrt2\sqrt{t^2+(1-t)^2},\quad
F_2=1-t+\sqrt2\sqrt{1+t^2},\quad
F_3=t+\sqrt2\sqrt{1+(1-t)^2}.
$$

The opposite sign can reach at most $r\sqrt{2/3}<w\sqrt3/6$ for $s<1$. On each preferred circle the region beyond the plane is a connected arc. All quarter-circle endpoints are strictly inside, so any positive region belongs to one flag. Thus counting positive supports gives exactly the number of crossing flags.

On $0\le t\le1/2$ the largest support is $F_2$. Rationalizing $F_2-F_3$ gives $(1-2t)[1-\sqrt2/(\sqrt{1+t^2}+\sqrt{1+(1-t)^2})]\ge0$. Likewise

$$
F_2-F_1=t\left[\frac{\sqrt2(2-t)}{\sqrt{1+t^2}+\sqrt{t^2+(1-t)^2}}-1\right]\ge0
$$

since the denominator is at most $1+\sqrt{5}/2$ and the numerator at least $3\sqrt2/2$. The maximum and minimum of this decreasing branch occur at $t=0$ and $1/2$. They give the two supplied thresholds.

* At $s_0=2(\sqrt2-1)\approx0.82842712$ the first tangencies occur at 30° modulo 60°. Strict crossings begin above this scale.
* At $s_1=4/(1+\sqrt{10})\approx0.96101229$ the last closures are isolated tangencies at 0° modulo 60°. Above this scale the binary gate stays open.

For **three** crossings the relevant function is the smallest support. $F_1$ decreases with $t$ and $F_3$ increases. The maximum of their minimum is the unique equality $F_1=F_3$. Substitution gives

$$
t_*=\frac{11-6\sqrt2}{7},\qquad
s_*=\frac{2}{F_1(t_*)}=\frac{2(3+\sqrt2)}9=0.980936347194\ldots,\qquad
\theta_*=\arctan\frac{1-2t_*}{\sqrt3}\approx9.23152048°.
$$

At equality one flag crosses and two touch simultaneously. Strict triples start above $s_*$ around $\theta_*$ and $60°-\theta_*$ in each sector. At 0.99 the three-arc intervals are approximately (6.652715°, 15.151218°) and (44.848782°, 53.347285°). They occupy **28.328343%** of a uniform turn. The three panels have the same counts and different labels.

## What a clock can miss

At 0.84 each sector opens from 28.280047° to 31.719953°. Both partners cross from 28.804520° to 31.195480°. The gate occupies 5.73318% of the angle, or 33.26579% of elapsed playback under the existing ease law. At a mean 15°/s that is 0.2293 or 1.3306 seconds per sector. Easing changes the time measure only.

| 144 samples | Closed | Single | Double | Open fraction | Mean count |
|---|---:|---:|---:|---:|---:|
| 0° offset | 138 | 0 | 6 | 4.1667% | 12/144 |
| 1.25° offset | 132 | 12 | 0 | 8.3333% | 12/144 |

Reversing the order preserves these histograms. The ordered IDs record the handoff. See [both grids](../../TriOcta_Lab/HarmonicGateGrid.png) and [the independent 044 trajectory comparison](../../044_Cylindrical_Harmonics/README.md). The point samples demonstrate a measurement effect. They do not explain the archived pyramid results.

## Reproducible evidence

[All flags for 20 poses](arcs.csv) · [Intersections, intervals, samples and isolated receiver trials](results.json) · [Generator](../../TriOcta_Lab/tests/gate_study.mjs) · [Validation](../../TriOcta_Lab/VALIDATION.md#inner-gate-and-harmonics)

The CSV gives 24 flags × 3 panels × 20 poses. Its root count includes touches. The JSON separates crossing roots from tangencies and gives the contact coordinates, signed gaps and nearest-side margins. The four ordered 144-point grids include IDs and touches on every panel. The other grids give counts. Rebuild in Command Prompt from TriOcta_Lab with the active local port, or omit the port for the stored 043 mesh.

~~~bat
conda activate torment
node tests\gate_study.mjs 49739
~~~

The receiver batches use a deliberately injected scalar link and retention coefficient. Their interpretation is in the [transfer controls](../../TriOcta_Lab/HARMONICS.md#transfer-test). The additional shared fraction in Boundary lab counts attainable exterior words. For the default comparison it is $2^{42}/2^{48}=1/64$ on each side. It assigns no probability to the evolving clock.
