# First entry of the turning triad

**The local interval calculation supports first entry at update 41** for the seed (1+i, 1+i, 1−2i) and the closed box obtained by varying each of its six real coordinates independently by ±10⁻⁹. This sharpens the sufficient entry at 50 in [TC §§2–5](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_TURNING_CAPTURE_COMPANION/publication/v0.1/main.tex). Keep the published tail estimate indexed from 50. The coefficients, amplitudes in [0.9, 1.1] and common ordinary phase arc of width ≤15° are exactly those of §2.

## Independent review

I checked the [interval implementation](../TriOcta_Lab/tests/atlas_papers_interval.mjs) against the equations and ran the [comparison test](../TriOcta_Lab/tests/atlas_papers.mjs) with the TC certificate. All 252 exact-seed coordinate enclosures through 41 overlapped the corresponding TC intervals. Overlap checks consistency. The separate box argument establishes the entry index.

- Each simultaneous update uses outward rounding, certified positive modulus denominators and the oriented determinant for the phase difference. The rotation Taylor remainder bound covers both series on the verified kick range |δ| < 0.01.
- Through update 40 inclusive, the B,C pair alone fails the 15° condition. At 41 all real parts are positive. All three dot products are positive and every absolute determinant divided by its dot product is below 0.2679 < tan(15°). The ordinary lifted angles therefore fit one arc. All three radii lie strictly inside the annulus.
- As an independent numerical check I propagated the box at 90 decimal places with mpmath.iv using direct atan2 angles, sine differences and complex rotations. All real parts stayed positive. B−C exceeded 15° at every earlier update, including a range within [16.0178°, 16.0221°] at 40. At 41 all phase differences were below 14.822° in magnitude and the radii lay in [0.98710, 0.99181]. The first turn lay in [0.011076071, 0.011076075].

This is a second computational review under the fixed coefficients. Larger perturbations, other parameters and floating-point trajectories outside the tested setup have no certificate here. The review does not constitute formal verification of the code.
