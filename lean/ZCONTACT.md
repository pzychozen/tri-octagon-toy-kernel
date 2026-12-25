# Four updates through the finite band

[Proposition and table](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_GEOMETRY_Z_CHIRAL_RESPONSE/publication/v0.3/manuscript.tex#L645) · [Reference coordinates](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_GEOMETRY_Z_CHIRAL_RESPONSE/publication/v0.3/manuscript.tex#L1353) · [Section geometry](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_GEOMETRY_Z_CHIRAL_RESPONSE/publication/v0.3/manuscript.tex#L259)

Run `lake build TriOctagon.ZContact`. The final theorem is [`ZContact.certificate`](TriOctagon/ZContact.lean). It quantifies over all six real coordinates of the initial triad and all six configuration entries, each within \(10^{-8}\) of its reference value, including the endpoints. The same configuration is used for all four updates. The observation schedule, PLUS placement, zero twist and weights \(1,1/2\) are fixed.

| Update | Signed height | Axis distance | Center distance | Finite band |
|---|---|---|---|---|
| 0 | (.3046, .3049) | (.1693, .1760) | (.3484, .3530) | Above the slab |
| 1 | (.16734, .16788) | (.10550, .1090) | (.1970, .2010) | Strictly inside |
| 2 | (−.1102, −.1075) | (.155, .160) | (.1886, .195) | Outside |
| 3 | (−.0939, −.0926) | (.1387, .1401) | (.1667, .1687) | Outside |
| 4 | (.1333, .1370) | (.1247, .1301) | (.1825, .189) | Outside |

All inequalities are strict. At the fourth update the harmonic has returned to its original value. The observation is closer to the axis than at step three, yet still outside.

## How Lean checks the result

1. [ZSeed](TriOctagon/ZSeed.lean) uses the paper’s radical expressions for the initial coordinates. [ZInterval](TriOctagon/ZInterval.lean) bounds roots, reciprocal and trigonometric terms by integer endpoints with outward rounding.
2. [ZStep](TriOctagon/ZStep.lean) factors the interaction as \(t(3-4t^2)\), where \(t\) is signed area divided by the two lengths. Normalizing after computing the area reduces repeated interval dependencies. A theorem proves equality to the native phase law at every guarded prestage. [ZClock](TriOctagon/ZClock.lean) verifies the guards and the exact schedule.
3. [ZRead](TriOctagon/ZRead.lean) evaluates the macro and chiral parts from the same state. [ZTable](TriOctagon/ZTable.lean) checks the table in units of \(10^{-5}\).
4. [ZBand](TriOctagon/ZBand.lean) fills the actual section via the twelve triangles from the axis to consecutive \(S_i,D_i,S_{i+1}\) edges. [ZFaces](TriOctagon/ZFaces.lean) places observation one strictly inside the triangle with endpoints \(D_1,S_2\), using an open set in three dimensions. For the other readings the proof checks a separating linear functional at **every** section vertex at that reading’s own height.

| Update | Functional on \((x,y)\) | Upper bound on section, strictly exceeded by observation |
|---|---|---|
| 2 | \(-x-2y\) | .335 |
| 3 | \(-y\) | .132 |
| 4 | \(-2x+3y\) | .451 |

Every post-initial observation is in the open slab and strictly inside the host incircle at its height. The result concerns these five observations. It makes no assertion about intermediate continuous motion, other parameters, or a binary64 implementation.
