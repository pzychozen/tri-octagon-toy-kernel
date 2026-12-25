# Disjoint radial bodies

[GM02 §2.3](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM02/GM02_DERIVATIONS.md#L121) applies a harmonic mean identity twice. The Lean proof establishes the needed means directly for the Newton kernel, its gradient and every Hessian contraction.

* `RadialSource.tangent` derives the vanishing tangential derivative from equality of the radial weights at \(u+tv\) and \(u-tv\) for \(u\cdot v=0\).
* Set \(r=|x|\) and \(D=|x+u|\). `RadialKernel.divergence` computes
  \[
    \operatorname{div}_u\left[
       \chi(u)\frac{|u|^2x-(x\cdot u)u}{r(r^2+x\cdot u+rD)}
    \right] = \chi(u)\left(\frac1D-\frac1r\right)
  \]
  on the support. Strict separation makes the denominator positive. `RadialMean.partial_zero` integrates each coordinate derivative by slicing. The weight is compactly supported, so the surface terms vanish. Normalization gives `RadialMean.exterior`.
* `RadialPair.gradient` and `RadialPair.hessian` use dominated differentiation on a neighborhood with a common positive separation. `CrossEnergy.double_newton` and `CrossEnergy.double_hessian` reflect the second weight and average over both bodies.
* `CrossEnergy.density_pair` integrates the assigned mass and moment densities in actual spatial coordinates. At \(r>\ell_1+\ell_2\) the result is exactly `Stores.energy`. `CrossEnergy.finite_rate` proves the derivative of the averaged energy for moving separation and frozen moments.

Each profile is the smooth, compact, normalized, nonnegative radial `PosedSource.Profile`. The proof starts from the Newton and dipole interaction kernels of the added static correspondence. It makes no claim about self-energy, intersecting support balls, arbitrary harmonic functions, or time evolution of the fields.
