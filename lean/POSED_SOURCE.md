# GM01 · Pose and smooth source profiles

[PosedSource.lean](TriOctagon/PosedSource.lean) formalizes the proposed source dictionary in [GM01 E1a–E1b](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM01/GRAVITY_AND_MAGNETISM.md#L175) and the [combined manuscript](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/02_fields.tex#L3). The namespace is `TriOctagon.PosedSource`.

## Spatial profiles

The three real coordinates use product Lebesgue measure. The radius is Euclidean, computed from the dot product. `Profile` accepts any smooth, nonnegative, normalized radial function supported in a prescribed closed ball. The explicit example `normalized` uses exp(−1/(a²−x·x)) inside radius a and zero elsewhere, divided by its integral. `bump_smooth` and `bump_integral` prove smoothness across the boundary and positivity of the normalization for every a > 0.

`translated` proves that shifting the profile preserves smoothness, compact support and normalization. `signed_center` uses radial symmetry to show the first moment about the origin vanishes. `barycenter` recovers the supplied center after translation.

## Frozen sources

A `Body` has a center, a dot-preserving linear pose of determinant one, a profile, a nonnegative baseline mass and a fixed triad. `radial_pose` checks that rotation leaves the profile unchanged. The magnetic moment still rotates with the pose. `regular` and `support` establish smoothness and localization of the paired mass density and magnetization.

`stored` and `components` give the two spatial integrals exactly,

\[
  \int \rho(x)\,dx=m_0+\alpha I,\qquad
  \int M(x)\,dx=\kappa R W.
\]

`density_nonnegative` requires positive α. `mass_positive` also requires positive baseline or positive intensity, allowing the zero preparation to be treated separately. `mirror_density` preserves the scalar density and reverses the magnetization under conjugation. `ensemble` and `ensemble_smooth` handle finite sums.

`fixed_pair` substitutes these integrated sources into the [fixed-center model](STATIC_LOAD.md) at supplied separation and direction. This identity holds for the assigned sources. It does not compute field integrals or establish the radial-source interaction theorem. The normalization preserves total mass and moment under spatial smoothing of a frozen preparation. A later native update can change both assigned totals.
