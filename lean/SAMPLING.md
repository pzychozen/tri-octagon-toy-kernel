# The 1,024-point contour sign

[GM06 · C17](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/04_receiver.tex#L91) · [Continuous sign](NATIVE_RIM.md) · [Quadrature](LOOPBOUNDS.md)

Run `lake build TriOctagon.Sampling` from `lean`. The theorem `Sampling.certificate` specializes `NativeRim.sampled` by proving the derivative estimate for the stated wire integral.

## Why the tangent matters

[WireRate.lean](TriOctagon/WireRate.lean) holds one source point fixed as the receiving point moves along its circle. For displacement $X$, unit tangent $T$ on the receiver and a unit source tangent $u$, the integrand is

$$
F_u(\theta)=|X(\theta)|^{-1}(u\cdot T(\theta)).
$$

`slopes` differentiates the distance factor and rotating projection twice. `gradient_bound` and `hessian_bound` give $1/\delta^2$ and $2/\delta^3$ under positive clearance. `bounds` includes contributions from both the receiver acceleration and the derivative of the tangent projection. Their joint coefficient is $3a/\delta^2$ for matched radii $a=b$.

## Integrating the bound

[Sampling.lean](TriOctagon/Sampling.lean) uses all three translated wire centers and the original signed launch in the contour integral. `rates` differentiates under each integral. `curvature` sums the absolute bounds to obtain

$$
|F''|\le\frac{ga\sum_i |j_i|}{2}
\left(\frac{2a^2}{\delta^3}+\frac{3a}{\delta^2}+\frac1\delta\right).
$$

`closed` proves equality at the angular endpoints. `within` supplies the interval derivative needed by the composite trapezoidal rule. `certificate` combines the discrete error and finite-area margin. It gives a negative sum for 1,024 equally spaced, exact signed readings at $R=100w$, with positive $g,\alpha,w$.

The assumptions include integrable wire profiles and derivatives, a regular receiver chart, a $C^2$ tangent trace, the inverse-distance wire formula and its matching Hessian-disk curl across the receiver. This is a static plateau calculation. `reassemble` checks frame restoration from inverse coordinates, which specialize to transpose coordinates for orthonormal frames. `tolerance` bounds extra error by $2\epsilon/b$ for tangent errors of magnitude at most $\epsilon$. No instrument precision or noise tolerance sufficient to retain the sign is presumed.
