# When a change of clock preserves the endpoint

Let $z,w:[0,1]\to\mathbb C^3$ be continuous paths with the same starting and ending configurations. Suppose the two Fourier modes $A,B$ stay nonzero on every point of the straight interpolation
$$
z(t)+r(w(t)-z(t)),\qquad 0\le t,r\le 1.
$$
Then every continuous choice of an optimal origin along $z$ induces one along $w$ agreeing at both endpoints. **All continuous choices along $w$ with that initial origin have the same final origin.**

## Direct proof

Write $g$ for the centroid and $p$ for the chosen origin along $z$. Its centered offset $p-g(z)$ squares to $-2A(z)B(z)$. For either Fourier mode $M$, the chord between $u=M(z(t))$ and $v=M(w(t))$ misses zero. In particular $u,v\ne0$ and $v/u$ avoids the closed nonpositive ray. Otherwise $v/u=s\le0$ and the chord meets zero at $r=1/(1-s)$.

This permits a continuous principal square root on each **ratio**, even if the individual modes wind around zero. Set
$$
S(t)=\exp\!\left(\tfrac12\log\frac{A(w(t))}{A(z(t))}\right)
      \exp\!\left(\tfrac12\log\frac{B(w(t))}{B(z(t))}\right).
$$
The induced choice is $q(t)=g(w(t))+(p(t)-g(z(t)))S(t)$. Squaring the centered offset proves optimality. At both endpoints $S=1$. Any competing continuous choice with the same initial origin has centered offset divided by this one equal to a continuous sign, necessarily $+1$ throughout.

## Lean and scope

The [Lean proof](../../lean/modules/Compare.lean) contains 14 named theorems. The theorem `regular_iff` uses Fourier linearity to equate the chord test with nonmerger on the full interpolation. Theorems `tracking`, `endpoint` and `transfer` give the formula, endpoint agreement and existence from one lift. Conversely, `different_forces_merger` locates a merger somewhere in the interpolation whenever the selected endpoints differ. A merger alone does not imply an exchange.

For the [clock experiment](Paths.md), the displacement of each site is fixed during a given segment. Convex interpolation of the site clocks gives exactly the configuration interpolation above. The separately certified spread inequalities rule out zeros of the mode chords. The result therefore applies to each amplitude segment, carrying the same final origin into the same kick segment. This argument uses the two modes alone. Host-anchor clearance is an additional requirement for readouts in the host chart.

The Lean comparison assumes continuity and chord clearance. The numerical bounds supplying clearance in the experiment are independent interval calculations. Run the package verification from Command Prompt in the `torment` conda environment with `python -B ../lean/verify.py`.
