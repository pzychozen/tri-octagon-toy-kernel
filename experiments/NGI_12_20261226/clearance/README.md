# How far can one shell turn inside the other?

**At a fixed width ratio of 0.84 the two shells touch after 6.529607°.** To complete the turn with the same clearance, the inner shell can contract to 0.42 of the outer width at 60° and expand to 0.84 at 120°. The resizing changes distances, yet it cannot change which vertices are nearest at a given angle.

[Numerical checks](report.json) · [Independent verification](check.mjs) · [043 coordinates](../../../notebook/043_Monster_Cube/geometry.json) · [Exact panel construction](../../../notebook/TriOcta_Lab/kernel_physics/geometry.py)

## What moves

The [043 counter-turn](../../../notebook/TriOcta_Lab/CUBE.md) turns the cubes relative to the shells. Both shells share the same frame. The [two layers](../../../notebook/TriOcta_Lab/web/cube-math.js#L114) have proportional widths. In this new experiment θ is the inner **shell** angle minus the outer **shell** angle, counterclockwise from above. The shells stay concentric. All lengths below use the current outer panel width. Neither the native recurrence nor the original viewer prescribes this motion.

## An exact clearance rule

Put d = √3/6 and a = (√2−1)/2. The three vertical welded seams have tips at z = ±a and cylindrical radius R = 2d. Their azimuths are 90° + 120°i, with i = 0,1,2 for seams 0–7, 3–4 and 10–11. Looking down the axis, the panels project onto the sides of the equilateral triangle joining these seams. Outward panel normals point at 150° + 120°i, and each supporting plane sits a distance d from the origin.

Write b = θ modulo 120° in [0°,120°). The maximum projection of the inner shell onto *each* outer normal is 2ds cos(b−60°), where s is the ratio of widths. The projected triangle attains its support at a corner. Thus the largest admissible ratio allowing tangency is

    s_max(θ) = 1 / [2 cos(b−60°)].

Any 0 < s < s_max gives strict clearance. Set s = c s_max for 0 < c < 1. This leaves a constant minimum normal gap d(1−c) while the size cycles between c and c/2. For fixed 1/2 < s < 1 the first positive contact is at 60°−arccos(1/(2s)). The strict fraction below assumes uniform angular speed.

| Fixed s or baseline c | First touch at fixed s | Strictly clear fraction of a turn at fixed s | Gap with adaptive ratio |
|---:|---:|---:|---:|
| 0.78 | 9.868342° | 16.45% | 0.063509 |
| 0.84 | 6.529607° | 10.88% | 0.046188 |
| 0.99 | 0.334705° | 0.56% | 0.002887 |

**The contacts lie on the finite panels.** For θ = 120°k + b, 0 < b < 120°, inner seam i touches outer panel i+k modulo three at s_max. The entire vertical contact segment has |z| ≤ a s_max. Its position along the panel from one welded seam to the next is λ = 1/2 + d tan(b−60°), strictly between 0 and 1. The octagon includes this whole rectangular strip up to |z| = a. At s = c s_max the orthogonal projection remains in that strip, so the normal gap is also the shortest surface distance. At b = 0 and s = 1 the shells coincide.

For s_max < s < 1 the two triangular outlines cross twice per panel at z = 0. One inner corner lies beyond that panel and its two neighbors lie inside the supporting half-space. Both crossings lie on the finite panel because their horizontal radii are strictly below 2d. The crossings extend vertically throughout |z| ≤ sa. A full turn at fixed 0.84 would therefore intersect actual material in this ideal zero-thickness model.

## Why reciprocal nearest choice ignores the scale

All 18 vertices lie on one sphere. Each squared radius is ρ² = d² + 1/4 + a² from the local octagon coordinates. For an outer vertex v and inner vertex w, with Q the rotation through θ,

    distance² = (1+s²)ρ² − 2s v·Qw.

At any positive s, maximizing the dot product is equivalent to minimizing distance on either side, including ties. A gate requiring both endpoints to prefer one another is an added observation rule. A threshold on absolute distance could behave differently.

## Exact switching angles

Each group contains one seam tip and two rim corners at each sign of height. Rim vertices have z = ±1/2 and cylindrical radius r = √(d²+a²). Their angles are the seam azimuth plus tφ, with t = ±1 and

    α = arctan(a/d) = 35.657129825°
    φ = 60°−α      = 24.342870175°
    β = arccos(√3 a)−30° = 38.978425043°.

Opposite signs of height can never win because the vertically reflected candidate is closer. A rim vertex always prefers some rim vertex of the same height. Its nearest such candidate is at most α away in azimuth. Its dot product is at least 1/4 + r² cos α, greater than the best possible seam value a/2 + rR.

Let τ be the absolute turn from the nearest multiple of 120°, between 0° and 60°. For a seam tip the best same-height seam score is a² + R² cos τ. The best rim score is a/2 + Rr cos(τ−φ). Their difference simplifies to

    (1/4−a/2) [cos τ − sin τ/√3 − 2a].

The bracket decreases through zero at β. Beyond β the seam tip prefers a rim, and the rim's own preference prevents a reciprocal link.

For the rim, midpoints between consecutive azimuths put the nearest region of the positive-offset corner at (0°,60°) relative to its seam, and the negative-offset region at (−60°,0°). Intersecting these intervals in both directions gives the table below. Write i for the inner group, j for the outer group and x for θ−120°(j−i) wrapped to [−180°,180°). Use the inner t for the last row.

| Eligible pair at equal height | Strict condition | Angular width | Same group | Different groups |
|---|---|---:|---:|---:|
| Seam tips | abs(x) < β | 2β | 6 | 12 |
| Rim corners, same t | abs(x) < φ | 2φ | 12 | 24 |
| Rim corners, opposite t | φ < −tx < 60°+φ | 60° | 12 | 24 |
| All remaining pairs | Never | 0° | 78 | 156 |

The count of strictly reciprocal pairs follows **18 → 12 → 18 → 12** as τ increases through φ, α and β. Exactly at those boundaries the strict counts are 6, 12 and 12. Allowing all tied choices makes them 24, 18 and 18. Strict choice requires a unique nearest neighbor on both sides, even if a competing neighbor would decline the match.

**The signed group offset predicts a timing shift.** Each row has exactly twice as many candidates in the larger group. At uniform speed both groups average (6×2β + 12×2φ + 12×60°)/(108×360°) = 4.557536% open time per candidate. Changing angular speed redistributes time without changing these windows.

## Check the boundaries

From this folder in a Conda-enabled Command Prompt, run

~~~cmd
conda activate torment
node check.mjs
~~~

The script reads the original mesh, uses the Lab's finite octagon test and computes all one-sided nearest choices directly from 3D coordinates. It compares those choices to the analytic windows for 7,200 equally spaced angles plus 252 boundary and near-boundary cases, at all three clearance factors. It checks 7,243,344 pair decisions, including exact ties. These are deterministic checks of the formulas. The derivation establishes the behavior between samples.
