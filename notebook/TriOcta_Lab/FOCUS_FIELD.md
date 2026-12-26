# Three rings and a shared focus

[Field implementation](web/focus-field.js) · [Independent quadrature checks](tests/focus-quadrature.mjs) · [Geometric fit](FOCUS_FIT.md)

**The added pressure model has a range where one point attracts nearby probes from all three directions.** With a weaker waist the probes can settle on a circle. A stronger waist can separate them into two groups above and below the center. A finite meeting region can contain all three outcomes.

This is an isolated mathematical experiment inspired by the sketch. The [earlier cone study](https://github.com/pzychozen/trioctagon-physics/blob/main/papers/COHERENCE_RETURNS_AND_PHASE_REMAINDER_BOUNDS/NEXT_DIRECTIONS_2026-10-31.md) left the central toroid and its motion law open. The continuity notes (local geometry notes) describe a finite meeting region and a possible curved return. Here we test local concentration. No circulation, native energy budget or return fraction follows from the test.

## What each ring does

Distances use the width of the Tri-Octagon as the unit. Treat the two large circles in a side section at height \(+H\) as cuts through one horizontal toroid of major radius \(R\) and tube radius \(a\). Mirror it at \(-H\). The waist has major radius \(r\), tube radius \(b\), and center height zero. The three total weights are \(1+\eta,\ 1-\eta,\ s\) respectively. The dimensionless bias \(\eta\) changes the end weights. The relative strength \(s\) compares the waist to **one** unbiased end ring.

Each ring contributes the angular **average** of a softened inverse-square potential around its centerline. For radius \(L\), height \(h\), tube radius \(t>0\) and weight \(w\), its contribution is

\[
 U_i(\rho,z)=\frac{w}{2\pi}\int_0^{2\pi}
 \frac{d\phi}{A-2\rho L\cos\phi}
 =\frac{w}{\sqrt{A^2-4\rho^2L^2}},\qquad
 A=\rho^2+(z-h)^2+L^2+t^2.
\]

The integral follows by substituting \(v=\tan(\phi/2)\) on the two half circles. The smoothing length is set equal to the tube radius by choice. We use total weight per ring, with no extra multiplier for circumference. This makes changing a radius at fixed weight a well-defined experiment. The potential is a synthetic repulsion. Its gradient supplies the force, so the force itself does **not** obey an inverse-square law.

Write \(U=\sum_i U_i\). The test probes follow overdamped motion \(\dot X=-\nabla U\), so \(dU/dt=-\|\nabla U\|^2\). This law allows settling. It cannot produce a periodic orbit with nonzero speed. The soft ring has no hard reflecting wall. Cone clearance, containment of the drawing and convergence of a probe are separate checks. The three azimuths sample the same field. Probes have no mutual force.

## The two limits on compression

Set \(D=R^2+H^2+a^2,\ d=r^2+b^2\). At the origin the axial force is \(-4\eta H/D^2\). Thus the original center is an equilibrium for symmetric ends. Unequal weights move the force balance away from the origin.

At \(\eta=0\), the Hessian at the center has two equal transverse entries \(k_\perp\) and one vertical entry \(k_z\), with no mixed terms. Differentiating the ring average gives

\[
 k_\perp=\frac{4(R^2-H^2-a^2)}{D^3}
           +\frac{2s(r^2-b^2)}{d^3},\qquad
 k_z=\frac{4(3H^2-R^2-a^2)}{D^3}-\frac{2s}{d^2}.
\]

When \(r>b\), the waist improves transverse confinement and weakens vertical confinement. The two end rings provide the opposite effect for the default sizes. In that regime a **strictly positive linear restoring rate in every direction** requires

\[
 s_{\rm low}=\frac{2(H^2+a^2-R^2)d^3}{(r^2-b^2)D^3}
 \quad <\quad s\quad <\quad
 s_{\rm high}=\frac{2(3H^2-R^2-a^2)d^2}{D^3}.
\]

For general geometry check both curvatures directly and require nonnegative \(s\). At \(r=b\) the waist has zero transverse curvature. At \(r<b\) the sense of the transverse inequality reverses. For regular rings \(r>b\), an overlap of the two strict bounds is equivalent to \((H^2-a^2)r^2>(2H^2-R^2)b^2\). Positive strength also needs \(s_{\rm high}>0\).

**Scaling insight.** Holding the ends and \(b/r\) fixed makes both thresholds proportional to \(r^4\). Halving both waist dimensions therefore divides the required strengths by 16. Varying \(r\) while keeping \(b\) fixed is a different scan.

For \(R=\sqrt3/6,\ H=0.5,\ r=0.115,\ b=0.027\), the two example end thicknesses give

| End tube \(a\) | Lower limit | Upper limit | Equal curvatures at \(s\) | \(k_\perp,k_z\) at \(s=.004\) |
|---|---:|---:|---:|---:|
| 0.032 | 0.001950884 | 0.006934833 | 0.004580223 | 18.8483, 30.1450 |
| 0.048 | 0.001943371 | 0.006842611 | 0.004528021 | 18.9174, 29.1978 |

The thinner example fits the close sphere with about 0.00402 width units to spare. The thicker one exceeds that sphere by about 0.01198, yet still has positive central curvatures. Local focusing does not enforce the geometric fit.

One curvature rises linearly with \(s\), the other falls. Where their intersection lies in the allowed interval, equalizing them maximizes the slower of the two linear relaxation rates at fixed geometry. The default geometry gives \(k_\perp=k_z\simeq24.1853\) there. This is a local criterion. A probe launched farther out may leave the basin.

## Why a ring can look like three foci

With balanced ends the field is even in \(z\) and depends on horizontal coordinates through \(\rho^2=x^2+y^2\). At the lower threshold the coefficient of \(\rho^4\) on \(z=0\) is

\[
 C_\perp=\frac{3(D-2R^2)^2-D^2}{D^5}
       +s_{\rm low}\frac{3(d-2r^2)^2-d^2}{2d^5}.
\]

At the upper threshold the coefficient of \(z^4\) on the axis is

\[
 C_z=2\,\frac{D^2-12H^2D+16H^4}{D^5}
        +\frac{s_{\rm high}}{d^3}.
\]

The default values are \(C_\perp\simeq498.142\) and \(C_z\simeq2604.383\). In each case the complementary quadratic curvature stays positive. Since the potential is analytic in \((\rho^2,z^2)\) near zero, increasing that complementary squared coordinate locally increases the potential. On the remaining axis the positive quartic term dominates. Both exact thresholds therefore still have a strict local minimum for this geometry, with slower relaxation along the flat direction. An endpoint marked marginal refers to its vanishing **linear** restoring rate.

Immediately outside the lower limit the transverse minimum moves out to \(\rho^2\sim-k_\perp/(4C_\perp)\). Rotational symmetry gives a **whole circle** of minima. Three probes 120° apart select three points on it. Immediately above the upper limit, the new minima lie at \(z\simeq\pm\sqrt{-k_z/(4C_z)}\). These local branches follow by solving the stationary equation in the squared coordinate, whose derivative at the transition is \(2C\ne0\).

| Default sizes, balanced ends | Nearby equilibrium observed by direct ring quadrature |
|---|---|
| \(s=.00175\) | Circle of radius 0.031100 at \(z=0\) |
| \(s=s_{\rm low}-10^{-7}\) | Circle of radius 0.00067944 |
| \(s=.004\) | One locally attracting center |
| \(s=s_{\rm high}+10^{-7}\) | Two axial minima at \(z=\pm0.00031400\) |
| \(s=.008\) | Two axial minima at \(z=\pm0.031802\) |

With a core radius of 0.012, the two near-threshold split examples lie inside the same core. Counting probes inside it cannot establish a unique point focus.

## Control with the same ring geometry

For one element at distance \(\ell\) in three dimensions, let its potential be \((\ell^2+t^2)^{-\nu}\). Direct differentiation yields

\[
 \nabla^2(\ell^2+t^2)^{-\nu}
 =2\nu\frac{(2\nu-1)\ell^2-3t^2}{(\ell^2+t^2)^{\nu+2}}.
\]

For ordinary inverse distance, \(\nu=1/2\), the unsmoothed potential is harmonic away from the rings. Its spherical average over any sufficiently small sphere equals its center value, excluding a strict interior minimum. With positive smoothing the Hessian trace is strictly negative for nonnegative weights with at least one active ring. This also excludes a minimum. The selected observer uses \(\nu=1\), where the trace can be positive. The choice of interaction law is essential to the result.

## Independent numerical checks

From the Lab folder in a Conda-enabled Command Prompt, run

~~~cmd
conda activate torment
node tests/focus-quadrature.mjs
~~~

The test sums 1,024 point contributions around each ring with a fractional angular offset. It compares the closed form and both force components at 144 locations and weight settings across six geometries. It differentiates the sampled potential with a five-point stencil, checks the center Hessian and both strength limits from sampled derivatives, and tests the two inverse-distance controls in 18 cases each. It also tests the fourth-power scaling, quartic coefficients and near-transition minima by direct bisection. With errors divided by the larger of one and the absolute reference, the largest force discrepancy was below \(4\times10^{-13}\) and the finite-difference discrepancy below \(4\times10^{-8}\). These are sampled numerical checks of the added equations.
