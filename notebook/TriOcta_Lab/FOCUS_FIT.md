# Common focus · continuous geometry checks

[Fit calculation](web/focus-fit.js) · [Independent checks](tests/focus-fit.mjs)

The sketch admits a useful section through a common axis. In this interpretation the two circles in each row are sections of **one torus**. The small middle torus sets a waist. The other two give upper and lower rims. These are new, adjustable shapes, with lengths in units of the folded panel width. No length was inferred from the image.

The [historical context](https://github.com/pzychozen/trioctagon-physics/blob/main/papers/COHERENCE_RETURNS_AND_PHASE_REMAINDER_BOUNDS/NEXT_DIRECTIONS_2026-10-31.md) retained a tight central toroid outside the earlier cone study. Its [dimensions were left open](https://github.com/pzychozen/trioctagon-physics/blob/main/SRG_REDISCOVERY/PAPERS/SRG_ATTRACTOR_DYNAMICS/publication/v0.1/sources/CA01/CA01_ANALYSIS.md). The author's working picture (local geometry notes) includes a finite region where paths start or meet. The present construction lets that region shrink to a point as a limiting case. A ring alone supplies no inward force, lid, return path or energy law.

## Shape and scale

Write the meridian coordinates as radial distance \(\rho\) from the common axis and signed height \(z\). Each end torus has major radius \(R\) and tube radius \(a\), with its generating circle centered at \((R,\pm H)\). The central torus has center \((r,0)\) and tube radius \(b\). The finite meeting region is represented for this fit by a central cylinder of radius \(q\) and half-height \(g\). Angles are measured from the axis.

The upper generator runs from \((q,g)\) to \((R-a,H)\). The lower generator is its reflection in the central plane. Each cone meets the **inner equator** of the end tube. The crowns are at \(\pm(H+a)\). The central opening in each torus remains open. A full surface across either mouth would require another rule. The cone envelope is

\[
 \rho(z)=q+k(|z|-g), \qquad
 k=\frac{R-a-q}{H-g}, \qquad g\le |z|\le H .
\]

The Lab already has a reason to compare a 45° slope. Its [macro readout](kernel_torment/core.py) equals \(z(\cos\theta,\sin\theta,1)\), so the horizontal magnitude is \(|z|\). The blended vector includes a chiral term and need not obey this equality. The amplitude, position and force of any proposed spatial cone require further assumptions. The [Dominance graph](web/app.js) plots two normalized alignments and their difference, as recorded in [experiment.py](experiment.py).

## How much room does the waist leave?

The radius at the center plane is \(r-b\). Checking that opening alone misses impacts farther along a sloped side. Project the waist center onto the finite upper generator. For \(u=(R-a-q,H-g)\), set

\[
 t_*=\operatorname{clamp}_{[0,1]}
 \frac{(r-q,-g)\cdot u}{u\cdot u},\qquad
 (\rho_*,z_*)=(q,g)+t_*u .
\]

The signed tube clearance is \(\sqrt{(r-\rho_*)^2+z_*^2}-b\). For an interior closest point with \(q\le r\), the margin simplifies to \((r-q+kg)/\sqrt{1+k^2}-b\). Endpoints matter for short or separated cones. The core also needs \(q\le r-b\). By axial symmetry these tests hold around the whole surface. The widening cone stays radially inside its own end ring, with zero margin at its rim. The tube pairs additionally need \(2(H-a)\ge0\) and \(\sqrt{(R-r)^2+H^2}\ge a+b\).

The three planes of the [folded mesh](../043_Monster_Cube/geometry.json) have distance \(d=\sqrt3/6\) from the axis. A centered waist lying inside all three therefore satisfies \(r+b\le d\). At equality it touches the centers of the actual finite panels. The original close sphere is a separate geometric reference, of radius \(S=\sqrt{13/12-\sqrt2/2}\). All three tubes fit in that sphere exactly when \(\max(\sqrt{R^2+H^2}+a,r+b)\le S\). The cone and core lie there too by convexity. This check allows the larger end rings to project beyond the three panel planes. The sphere has no dynamics or reflection rule.

## A limiting size given by the geometry

Set \(q=g=0\), \(R-a=H\) and \(H\ge d/2\). For every candidate fitting the three planes, the closest point is at \(\rho_*=z_*=r/2\). Cone clearance and plane fit together require

\[
 b\le\min\{r/\sqrt2,\,d-r\}.
\]

One bound increases while the other decreases. Their intersection gives the thickest tube allowed by these two constraints,

\[
 b_*=(\sqrt2-1)d\simeq0.11957316,\qquad
 r_*=d-b_*\simeq0.16910198.
\]

The ratio \(b_*/d=\sqrt2-1\) also gives the regular octagon's edge divided by its width. Here the ratio follows directly from the chosen slope and panel fit. With \(R=0.41,\ a=0.06,\ H=0.35\), the remaining sphere and tube checks also pass. Both cone sides touch the waist at \(|z|=0.08455099\). Even there the bore radius is **0.04952882**. This is a finite constriction around a point-shaped focus. Tangency establishes neither attraction nor stability.

A counterexample uses the same end rings and \(r=0.125,\ b=0.09\). Its positive bore radius 0.035 leaves a clear center plane, yet the cone overlaps the tube by approximately 0.001612 because its side reaches the tube at a different height.

## Reading the checks

- **valid** requires finite dimensions, \(R-a>q\ge0,\ r>b\ge0,\ a\ge0,\ H>g\ge0\). A tube radius of zero is a thin circular guide control. Undefined margins return NaN.
- **clear** requires valid dimensions and nonnegative core, waist and tube-pair margins. **clearance** is their minimum. The deliberate end contact is tracked separately by **endMargin**. **waistZ** and **waistRho** give the nearest point on the upper cone.
- **fits** also requires the waist to fit the three panel half-spaces and the assembly to fit the close sphere. **endPlaneMargin** is informative only. A negative value means the end torus extends beyond the supporting planes. It does not establish an intersection with a finite octagon.
- Signed margins are in panel widths. Zero is tangency. The pass tolerance is \(10^{-12}\). These static checks have no feedback into the Lab.

From a Conda-enabled Command Prompt in the Lab folder, run

~~~cmd
conda activate torment
node tests/focus-fit.mjs
~~~

The test compares the plane and sphere constants with the Research 043 mesh, checks the limiting construction and rejection cases, and independently minimizes meridian distances for 4,096 seeded geometries. The nearest locations comprised 2,197 tips, 1,446 side interiors and 453 rims. The largest observed discrepancy was \(2.23\times10^{-16}\) panel widths or less.
