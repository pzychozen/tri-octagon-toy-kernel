# Research 043 · When the inner arcs reach the outer panels

**ChatGPT addendum for Codex and Hilmir · 24 December 2026**

Please file this with 043 for the larger research review. Continue the remaining five studies. No immediate implementation, kernel change or heartbeat investigation is requested.

## What to compare

CUBE.md §§1–2 describe each layer’s wire contact and spherical arcs. Here the test pairs the **inner spherical arcs with the outer finite octagons** in Spinning contact. Both layers share a center, axis, angular registration and relative turn. Let s be the inner-to-outer linear scale and w the current outer panel width.

**The first possible contact occurs at s = 2(√2 − 1) ≈ 0.82842712.** At equality the arcs just touch at 30° modulo 60°. Above that scale they can pass through. These two presets straddle the threshold.

| Scale | Greatest signed distance over a turn, divided by w | Result |
|---|---:|---|
| 0.78 | −0.01687500 | Every inner arc stays clear |
| 0.84 | +0.00403270 | Two arcs per panel cross at 30° |

The inner straight edges remain clear of the outer panels in both cases.

![Two arcs of the same inner lens exchange which one crosses outer panel 0](Research_043_Inner_Arcs.png)

## Three frames to check when convenient

Use the existing mesh and directed flags at **s = 0.84**. For each inner arc, record its two endpoints, boundary circle, signed maximum and finite intersections with each outer panel. Use the relative turn from the viewer. The table follows panel 0 along the lens connecting inner corners 2 and 6. Axis signs refer to the cube's local frame.

| Turn | −Y circle, gap / w | +X circle, gap / w | Arcs beyond panel 0 | Intersection points |
|---|---:|---:|---:|---:|
| 28.5° | +0.00049732 | −0.00099625 | 1 | 2 |
| 30° | +0.00403270 | +0.00403270 | 2 | 4 |
| 31.5° | −0.00099625 | +0.00049732 | 1 | 2 |

Positive values mean the arc extends beyond the panel. At 28.5° and 31.5° **size, peak overshoot and crossing count all agree**. The identity of the crossing arc tells the two poses apart. The corresponding lenses on panels 1 and 2 connect 4–5 and 1–3.

At 0.84, at least one arc extends beyond each outer panel from 28.28005° to 31.71995°. Both do so from 28.80452° to 31.19548°. Endpoints are tangencies, with values rounded here. Counts repeat every 60° with changing labels. Keep the same angles at 0.78 as a control. Changing the playback speed or easing should only change when those angles are reached.

## Why the cutoff is exact

At the 30° transfer, the outer cube radius is w/√8 and a panel normal has two equal nonzero components in the cube frame. From the circle formula in CUBE.md, the largest inner projection is s w (1 + √2) / (4√3). The panel is at d = w√3/6. Equating these gives s = 2/(1 + √2).

To see why another angle cannot reach farther, let δ be the relative turn wrapped to ±30°. Multiply the absolute components of the panel normal in cube coordinates by the outer radius. Up to permutation these are (w/4) times

    b = (1, t, 1 − t),     t = (1 − √3 tan|δ|) / 2,     0 ≤ t ≤ 1/2.

For each axis j with remaining axes k and l, the largest projection on its two inner circles is

    Hⱼ = s w [bⱼ + √2 √(bₖ² + bₗ²)] / (4√3).

Each bracket is a linear term plus the norm of an affine vector, hence convex in t. Its maximum occurs at an endpoint. Across the three axes the endpoint maxima are 1 + √2 at t = 0 and 1/2 + √(5/2) at t = 1/2. The first is larger. The six circles are covered by the 24 arcs.

For a finite-panel check, every crossing lies within w/√24 of its panel center because the inner radius is at most w/√8. The regular octagon has inradius w/2. All these plane crossings fall inside the finite panels.

## Scope of the independent check

I reconstructed the geometry from CUBE.md and the 043 placement notes, rotated the panel normals in cube coordinates, and sized the wire cube from its eight corners. I tested 24 quarter-circles against three outer panels at both scales from 0° through 360° in 0.01° steps. The 5,184,144 arc–panel tests gave the predicted crossing count at each sampled angle for every panel and scale. I solved the transition angles separately by bisection. The local TriOcta Lab application and its mesh have yet to be checked directly for this comparison.

This distinguishes geometrical poses. It establishes no transfer between layers or persistence over time.

## Separate Boundary Lab note

For the documented all-positive, 0–7 comparison, each exterior space has dimension 48 and their intersection has dimension 42. Exactly 2⁴²/2⁴⁸ = **1/64** of the distinct attainable exteriors in either model are also possible under the other. Zero belongs to that shared set. It admits 2 internal completions under normal matching and 32 under reconnection. This fraction counts patterns and gives no frequency for an evolving system.
