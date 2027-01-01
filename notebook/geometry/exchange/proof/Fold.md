# Which observation selects a right angle?

**A right angle uniquely maximizes the projected area seen along the hinge at every off-axis position.** The projection direction matters. Maximizing mean squared area in the rectangle's own plane over four octagon directions selects $\cos\phi=1/3$ instead. Both are conditional theorems for a chosen static comparison.

## Which construction?

In the original barrel picture the two centres are separated along the viewing axis. Treating the mirror hinge as a viewing axis is an additional choice. The barrel description does not specify a map from those circles to these four optimizing origins. Independently, [Paper C §7](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_C/publication/v1.0.1/PAPER_C_EXACT_TRIOCTAGON_GEOMETRY_PUBLICATION_v1.0.1.md#L217-L239) gives a 60° fold from a reversed stacked reference, a 60° interior dihedral and 120° between outward normals. Replacing those angles with 90° would change the welded module.

## Four origins and two competing optima

For the earlier deformation $F_j-\tfrac12w^2\overline F_j$, the optimal origins are $\pm w$. Reflection gives $\pm\bar w$. Write $w=x+iy,\ c=\cos\phi,\ s=\sin\phi$. Put the first pair in the horizontal plane and rigidly embed the second in the tilted plane. [Fold.lean](../../lean/modules/Fold.lean) proves the resulting set is $\{a,b,-a,-b\}$, where

$$
a=(x,y,0),\qquad b=(x,-cy,sy).
$$

All four positions are distinct whenever $y\ne0$ and $-1<c<1$. Their span is at most two-dimensional. Equal diagonals bisect each other, and adjacent edges are perpendicular. Squared sides are

$$
N=2(1+c)y^2,\qquad F=4x^2+2(1-c)y^2.
$$

The square criterion $x^2=cy^2$ admits many folds. In the flat comparison a unit pair at $45^\circ$ already works. At the halfway phase $w=i$ the flat pair coincides with its negative partner, while a right fold produces four points with squared sides 2. At the hinge $y=0$, every fold has a collision.

* **End view.** Project along the real axis onto the last two coordinates. The determinant of the projected edges has magnitude $2y^2|s|$. For each $y\ne0$ this attains its maximum exactly at $\phi=\pi/2$ in $[0,\pi]$. The proof uses no square constraint. A camera facing the rectangle measures a different area.
* **Worst separation.** The largest $r$ with $\min(N,F)\ge 2r y^2$ for every $w$ is $1-|c|$, with equality witnessed at $w=i$. This criterion also uniquely selects a right fold. The raw worst separation over the full unit loop is zero for all folds because of the hinge.
* **Four octagon diameters.** For a unit starting $w$, take four consecutive $45^\circ$ rotations starting at $w$, with opposite points already supplied by the signs. The mean of $NF$, the squared in-plane rectangle area, is exactly
$$
\frac83-\frac32(c-\tfrac13)^2.
$$
The starting phase cancels. The optimum occurs at approximately $70.53^\circ$. At that fold the end-on area is below its maximum. This sampling choice uses an octagon's directions and requires no particular panel or native dynamics.

## One shared point or two projected points?

Set the length unit to $R/\sqrt{12}$. The two circle centres are $\pm\sqrt3$, the other vertices are $\pm3i$, and the centroids are $\pm i$. [Common.lean](../../lean/modules/Common.lean) derives from the original channel definitions
$$
M_\pm(p)=\frac{4+2u_\pm}{3(4+u_\pm)^2},\qquad
u_\pm=|p\mp i|^2.
$$
For a single planar point, $u_++u_-=2+2|p|^2$. Away from zero at least one $u$ exceeds 1, giving a score strictly below $2/25$. At zero both equal $2/25$, so the unique maximin retains **24/25** of the ceiling $1/12$. A spatial point physically belonging to both nonparallel planes must lie on the hinge. The same maximizer remains available there.

An alternative observer is a single spatial point whose two orthogonal projections define distinct local origins. When $s\ne0$, take
$$
P=(0,1,(1+c)/s).
$$
Its local projections are $+i$ and $-i$, so each face attains the full twelfth. At a right angle $P=(0,1,1)$. This example pinpoints the shared-coordinate assumption in the 24/25 bound.

## Replay

From the exchange directory in Command Prompt, run

```bat
conda activate torment
python -B ../lean/verify.py
```

All 37 named results passed (28 in Fold and 9 in Common). The printed axiom checks of the principal statements returned only `propext`, `Classical.choice` and `Quot.sound`.
