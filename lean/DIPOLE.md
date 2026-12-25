# From a circular wire to the dipole estimate

[GM04 · C04](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/02_field.tex) · [Differentiated Newton kernel](LOOPBOUNDS.md)

Run `lake build TriOctagon.SourcePotential` from `lean`. The four modules work in a right-handed orthonormal frame centered at the source, with the circle in the $xy$ plane and normal $e_z$. Distances and vector bounds use the three-coordinate Euclidean dot product.

## The curl before restriction to the axis

[CircleWire.lean](TriOctagon/CircleWire.lean) defines the projected potential by the inverse-distance line integral. For a fixed test direction $w$, `rotation` uses the ordinary coordinate formula

$$
w\cdot(\nabla\times V)=\sum_i\partial_i\big[V\cdot(w\times e_i)\big].
$$

With positive clearance from the wire, `line_rate` differentiates under the angular integral. `curl` obtains the oriented cross-product integral. `axial` then restricts to the axis, giving $V=0$ and $H=gja^2e_z/(2\sqrt{a^2+u^2}^{\,3})$ at displacement $u e_z$ for any positive radius $a$ and signed current $j$. The transverse derivatives survive the restriction.

## Two disk identities

[CurlDisk.lean](TriOctagon/CurlDisk.lean) constructs a polar Green chart for a linear combination of the two integrands. The field calculation uses the zero trace of the Newton Hessian away from the origin. `regular` proves the required differentiability and integrability when the observation point is outside the closed disk. `field_disk` obtains the integral of the Hessian applied to the disk normal, tested against any $w$.

[SourcePotential.lean](TriOctagon/SourcePotential.lean) defines $\Phi(p)$ as the disk integral of inverse distance. For positive uniform clearance, `derivative` differentiates this integral in any fixed direction. `identity` gives the projection of $V$ onto $q$ as $gj/(4\pi)$ times the derivative of $\Phi$ in direction $e_z\times q$. This is the scalar triple product form of the gradient identity. The filled disk serves as an integration domain.

## All observation directions

[Dipole.lean](TriOctagon/Dipole.lean) takes $p=rn$ with arbitrary unit $n$ and $r>a$. The lower clearance $r-a$ follows from the geometry. With $m=\pi a^2j e_z$, `center_term` gives the leading field $g[3n(n\cdot m)-m]/(4\pi r^3)$. `axial_factor` and `equator` recover the factors $2m$ and $-m$.

`remainder` applies the centered Taylor estimate to each unit projection. `projected` reconstructs the three-component curl. `norm_bound` tests against the normalized remainder itself to give, for $g>0$,

$$
\left\|H-\frac{g}{4\pi r^3}[3n(n\cdot m)-m]\right\|_2
\le \frac{3g|j|a^4}{2(r-a)^5}.
$$

`far_field` gives the coarser $48g|j|a^4/r^5$ bound in every unit projection for $r\ge2a$. These are absolute error bounds for the adopted static observation. No physical identification or change to the native dynamics follows.
