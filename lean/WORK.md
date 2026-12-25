# Projected dynamics and interaction work

Run `lake build TriOctagon.Work TriOctagon.Stores TriOctagon.GravityBox TriOctagon.Magnetic` from `lean`.

## What the native step can distinguish

[Work.lean](TriOctagon/Work.lean) · [GM01, D1–D7](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM01/GRAVITY_AND_MAGNETISM.md#L77)

- `Work.projection` and `underdetermination` prove equality of the projected native iterates for arbitrary appended mechanical rules. Two explicit extensions differ in the mechanical coordinate.
- `Work.localized_divergence` differentiates the Gaussian component by component. The result is $-2b(W\cdot r)e^{-r^2}$. A nonzero coefficient and nonzero dot product violate the zero-divergence requirement.
- `Work.independent_phase_failure` flips only the first coordinate. The fixed prestage fails covariance for every nonzero graph coupling.
- `Work.real_witness`, `real_mass` and `no_state_correction` use the silent real input $(1,1,1)$. The specified update changes each assigned mass by $\alpha/50000000$. No single internal compensation can balance the gravitational work at two different positive separations.

## Magnetic obstruction

[Magnetic.lean](TriOctagon/Magnetic.lean) · [Fourier preparation](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/01_native.tex#L58) · [Pair potential and obstructions](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/02_fields.tex#L49)

`Magnetic.native_step` proves the native update of the unnormalized Fourier vector from the actual prestage and phase rule. Cubing each input phase gives one, so the third-harmonic kick vanishes. `silent` and `exposed` give initial $W=0$ and final $|W|^2=812250003/40000000000000000$. For identity poses, `angular_difference` and `no_common_correction` verify that the perpendicular and parallel placements differ in work by $3C\kappa^2|W|^2/r^3$. Common contributions, including the gravitational change, cancel in this comparison.

## Simultaneous work and frozen directions

[Stores.lean](TriOctagon/Stores.lean) · [GM02 feedback](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/03_feedback.tex#L1)

`Stores.simultaneous` takes the stated pair potential at fixed geometry and proves the exact finite work split using arithmetic means of both endpoint fields. The continuum reduction to that pair potential is a premise.

`path_work` uses the chain rule and fundamental theorem of calculus along the affine segment in a real normed space. The two frozen directions may occupy disjoint coordinate blocks. The potential must admit the supplied continuous derivative along that segment. `energy_defect` computes the exact change of the declared pair-plus-stores account as $2\sum_a S_a s_a\mathcal R_a$. `conservation` proves cancellation at any solution. `neutral`, `nonneutral`, `immobile` and `zero_direction` distinguish zero load from zero native displacement.

[Separate accounts](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/07_bounds.tex#L58) require their own work. `Stores.self_change` starts from the specified effective self-energy coefficients. `kinetic_change` holds canonical momentum fixed. `Work.native_potential_change` checks the exact nonzero native potential change on the real witness. `Stores.extra_account` gives the criterion for any additional term to preserve the declared conservation law.

## Which root is selected?

[GravityBox.lean](TriOctagon/GravityBox.lean) · [Gravity box equations](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/07_bounds.tex#L1)

For $0\le\gamma\le1/10$ and $0<\zeta\le1/300000000$, `GravityBox.unique_pair` proves a unique solution of the two stated gravity equations on $[1/2,3/2]^2$. The equations force equal gains there. For positive load, `three_roots` classifies all real roots of the scalar cubic. One is negative, one is the selected gain and one exceeds two.

All source, store and pose choices here describe the added correspondence. The calculations leave the executable kernel unchanged. No physical calibration or nonlinear stability conclusion follows.
