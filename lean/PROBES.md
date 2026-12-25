# Point samples, broken paths and the added rim

[GM06 observation](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/01_coaxial.tex#L6) · [Registered frame](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/PAIRED_DRIVING_EXTERIOR_IDENTIFIABILITY/publication/v0.1/foundations.tex#L31) · [WT coordinates](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/02_setting.tex#L14) · [Distinctions](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/05_scope.tex#L14)

## GM06 · C01

[ProbePaths](TriOctagon/ProbePaths.lean) puts the source circle in the arclength variable \(s\) and differentiates it. For positive radius and orthonormal axes, `arc_rate` and `unit_direction` give its signed unit tangent. `observe` takes two histories evaluated at the retarded time \(t-d(s)/c\). With scalar history zero and tangent history constant \(j\), `steady` removes the time dependence and gives

\[
U=0,\qquad V=\frac{g j}{4\pi}\int_0^{2\pi a}\frac{\gamma'(s)}{|P-\gamma(s)|}\,ds .
\]

Use positive speed and gain, a clear observation point and integrable histories. Lean's total division and integral conventions make the algebraic reduction more general. They do not give a physical meaning to singular inputs. The observation law is an adopted premise.

## GM06 · C20

`restore` proves both inverses for the frame with columns \(e_r,e_z,-e_\psi\). `overlap` counts the labels of the five height rings and the three radius rings. `bearings` distinguishes the twelve azimuths, and `sites` proves the image has exactly 84 Cartesian centers for every positive vertical scale. The common ring at radius 3 and height 0 shares the same frames. These are center samples. The [contour](LOOPBOUNDS.md) needs separate observations.

[BrokenPaths](TriOctagon/BrokenPaths.lean) selects the six actual endpoint angles of each hand. For each of upper and lower, `concatenate` and `endpoint` join the edges in the order \(0,1,2,3,4,5,0\). `separate` puts the entire paths in opposite open half-spaces. `nonplanar` tests an arbitrary affine plane on the three upper vertices and the first elbow. Only a zero normal can satisfy those equations. This rules out identifying the upper path with a circular rim.

Run `lake build TriOctagon.ProbePaths TriOctagon.BrokenPaths` in the Lean directory.
