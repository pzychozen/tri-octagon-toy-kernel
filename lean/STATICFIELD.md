# Frozen-source field construction

[GM01 E3–E8](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM01/GRAVITY_AND_MAGNETISM.md#L193) introduces static physical laws for frozen preparations. The modules use Cartesian derivatives and volume integrals in real three-space. Write \(C=\mu_0/(4\pi)\).

## Results independent of an all-space Green theorem

* `BoundCurrent.continuity` shows \(\operatorname{div}(\operatorname{curl} M)=0\). `BoundCurrent.ensemble_moment` integrates the actual curl of a finite sum of translated, posed profiles. For every component, \(\frac12\int x\times J_b\) equals the sum of assigned moments.
* `TransverseMode.solution` is an equivalence for complex amplitudes and a nonzero real wavevector. Both Fourier constraints together determine the transverse projector. Its premises are the mode equations. No transform at zero frequency is used.
* `CurrentPotential.scalar` and `CurrentPotential.vector` evaluate the actual Newton integrals outside a radial body. `CurrentPotential.weighted` transfers the source derivative from the compact profile to the kernel. Coordinates are relative to the source center.
* `ExteriorField.dipole` differentiates that vector potential to recover the dipole field exactly throughout the exterior. `lap_g`, `coulomb`, `div_b` and `curl_b` check the vacuum equations there. `FrozenFields.gravity_decay` and `FrozenFields.magnetic_decay` establish spatial decay in all directions.
* `FrozenFields.field_energy` integrates \(m_1\Phi_2-\mu_1\cdot B_2\) over the first body's profile. Under strict separation it equals the finite pair energy proved in [the radial reduction](RADIALPROFILE.md).

## Conditional all-space result

`FrozenFields.ScalarInverse` records the scalar Newton operator assumptions for smooth compact densities. The defining integral exists, is smooth, commutes with first derivatives of the source and satisfies \(\Delta Nf=-4\pi f\). These analytic properties across the singularity remain premises.

Given that scalar interface, `FrozenFields.gravity`, `vector_poisson`, `coulomb`, `gauss` and `no_free_current` derive the field equations, with `radial_laws` specializing to the same potentials at every point, including inside the body. This deduction assumes no magnetic equations. Existence of the scalar inverse with these properties and uniqueness of the all-space solutions are outside the proof. All results belong to the added static correspondence and leave the native recurrence unchanged.
