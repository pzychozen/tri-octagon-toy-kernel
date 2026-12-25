# SRG Origins v0.1.1 · Geometry, finite parts and reflection

**SRG-ORIG-01 stays partial.** Run `lake build TriOctagon.OriginsComparison` from the Lean directory. The namespace is `TriOctagon.OriginsProbe`.

## Which measurement gives which sign?

| Measurement | Proved value | Lean entry point |
| --- | --- | --- |
| Squared inradius divided by squared side in the canonical equilateral triangle | \(1/12\) | [inradius](TriOctagon/OriginsCircles.lean) |
| Same numerator using squared triangle circumradius instead | \(1/4\) | [inradius](TriOctagon/OriginsCircles.lean) |
| Limit of the cycle frequency sum minus its sine integral | \(-1/12\) | [Cycle.finite_limit](TriOctagon/OriginsComparison.lean) |
| Limit of the integer-weighted exponential sum minus its continuum integral | \(-1/12\) | [weighted_difference](TriOctagon/OriginsComparison.lean) |
| Slope at zero of \(G(t)-1/t+1/2\) after removing the pole | \(1/12\) | [removed_slope](TriOctagon/OriginsFinitePart.lean) |
| Finite part of the negative derivative of \(1/(2\sinh(t/2))\) | \(1/24\) | [shifted_limit](TriOctagon/OriginsFinitePart.lean) |

[Section 3.1](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_ORIGINS_FROM_GEOMETRY_TO_RECURSION/publication/v0.1.1/manuscript/SRG_ORIGINS_v0.1.1.tex#L380-L411) uses equal circles. [OriginsCircles](TriOctagon/OriginsCircles.lean) derives the intersections and separates the canonical \(d=a\) case from \(d=\sqrt2a\). For radius \(a>0\), the common intersection and area equality \(ay/2=3ar/2\) yield both ratios. Uniform scaling preserves them. The existing digit bounds give \(0.003660<\gamma_*-1/12<0.003662\).

[Section 5.3](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_ORIGINS_FROM_GEOMETRY_TO_RECURSION/publication/v0.1.1/manuscript/SRG_ORIGINS_v0.1.1.tex#L644-L678) specifies a unit circumference. [OriginsCycle](TriOctagon/OriginsCycle.lean) sums the sine modes and integrates the same dispersion. The zero mode contributes zero. For every integer \(N>1\), the sum is positive and strictly below its bulk. [OriginsCotangent](TriOctagon/OriginsCotangent.lean) derives an analytic remainder by dividing sine and cosine near zero. [OriginsComparison](TriOctagon/OriginsComparison.lean) connects the sum to the square roots of the existing ring eigenvalues and checks

\[
S_N-S_N^{\rm bulk}
=-\frac1{12}-\frac{\pi^2}{720N^2}
-\frac{\pi^4}{30240N^4}+O(N^{-6}).
\]

[Sections 5.3a and 5.4](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_ORIGINS_FROM_GEOMETRY_TO_RECURSION/publication/v0.1.1/manuscript/SRG_ORIGINS_v0.1.1.tex#L686-L773) instead vary a real cutoff. [OriginsDamping](TriOctagon/OriginsDamping.lean) proves both convergent sums for \(t>0\), divergence of the original geometric series for \(t<0\), and the chain-rule distinction \(G'(-t)=G'(t)\) versus \((G(-t))'=-G'(t)\). [OriginsRemoval](TriOctagon/OriginsRemoval.lean) and [OriginsFinitePart](TriOctagon/OriginsFinitePart.lean) construct an odd real analytic extension of the regular part. Differentiating an explicit analytic remainder gives the coefficients through (21d), including both signs in (21e). The proof of the limits uses real analysis and needs no assignment to the divergent undamped series. The complex radius of convergence and a general Bernoulli expansion are outside these proofs.

## What can a spatial half-turn explain?

[Section 5.5](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_ORIGINS_FROM_GEOMETRY_TO_RECURSION/publication/v0.1.1/manuscript/SRG_ORIGINS_v0.1.1.tex#L775-L809) adopts a ring torus with fixed \(R_T>\rho_T>0\). [OriginsSweep](TriOctagon/OriginsSweep.lean) distinguishes the plane mirror, half-turn and sweep, proves distance preservation and exhibits a point a single half-sweep misses. [OriginsReflection](TriOctagon/OriginsReflection.lean) reconstructs both angles. The union of the two half-sweeps equals the entire implicit surface. The two disjoint meridional circles have different geometry from the overlapping vesica.

**Additional conditional deduction.** The proposed equation \(F(-t)=Q_z(\pi)F(t)\) on the punctured real line allows every choice of ring radii. A simple witness uses one profile point for positive inputs and its opposite for negative inputs. Yet **no such map can extend continuously across zero**. Its limit would be fixed by the half-turn, hence lie on the rotation axis. Every surface point stays at least \(R_T-\rho_T>0\) from that axis. See `possible` and `no_extension`. This obstruction concerns a fixed strict ring and a two-sided limit. It leaves punctured maps and changing or degenerate radii open.

The source leaves the intended correspondence unresolved. These tests select no conversion from cutoff to physical angle and supply no dynamics. Historical provenance, the larger paper and any physical interpretation retain their separate evidentiary requirements.
