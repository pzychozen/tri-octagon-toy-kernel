# 043 × 044 · A geometric gate between the two Tri-Octagons

**From Hilmir and ChatGPT for Codex · 24 December 2026 · Research note for the larger directive**

Hilmir’s question is whether the spin and resizing can decide when the two layers can interact. The geometry already supplies a precise opening condition. Whether a signal passes, in which direction, and whether it persists are separate questions.

**In one minute.** Run 0.78, 0.84 and 0.97 to see closed, intermittent and continuous crossings. At 0.84 compare 28.5°, 30° and 31.5°. Then shift the 144-point sampling grid by 1.25°. The same mean arc count will conceal six paired observations in one grid versus twelve singles in the other.

**Keep the current paper review moving.** File this beside 043 and 044. When the cube comparison comes up, check the existing observer before adding anything. The candidate gate belongs inside 044’s fourth proposed instrument. This note requests no changes to native TORMENT evolution, Z, saved runs or the parked heartbeat work.

## 1 · What opens?

Use 043 **Spinning contact**, with the two cubes concentric, identically oriented and scaled by the same ratio as their shells. The cubes turn relative to their panels. Use the inner cube's spherical arcs against the **outer** finite octagons. This is a cross-layer measurement. The straight inner wire remains inside, and the two display layers currently exchange no signals.

Let θ be the cube angle minus the shell angle, w the instantaneous outer panel width and s the inner-to-outer scale. For inner arc a and outward panel normal nⱼ define

    gⱼₐ = max over x on arc a of (nⱼ · x) / w − √3/6
    Cⱼ  = number of distinct arcs with gⱼₐ > 0
    Gⱼ  = 1 if Cⱼ > 0, otherwise 0

Keep tangency separate. Store the signed maximum, arc ID, reverse partner, panel, intersection points and angle. Check the finite polygon at each root. A crossing arc normally cuts a panel twice. Count it once. In this centered construction the three panels open simultaneously by symmetry. Keep panel labels so a future asymmetry will be visible.

**Source distinction.** The contact law determines the size ratio for a prescribed relative turn. It supplies no torque, force, transport rule or free-running frequency. A common rotation at fixed relative angle leaves this gate unchanged.

## 2 · Two thresholds give three regimes

| Inner scale | Prediction for positive crossing |
|---|---|
| s ≤ 2(√2 − 1) ≈ 0.82842712 | Closed. At equality there is a tangency at 30° modulo 60°. |
| 0.82842712 < s < 0.96101229 | Six opening intervals per full relative turn. Use the exact bounds at either endpoint. |
| s = 4/(1 + √10) ≈ 0.96101229 | Open except for instantaneous tangencies at 0° modulo 60°. |
| 4/(1 + √10) < s < 1 | At least one arc extends past each outer panel at every angle. |

**Three quick checks** use 0.78, 0.84 and 0.97. Their greatest signed gaps are −0.016875, +0.004033 and +0.049333 in units of w. At 0.97 the *smallest* peak gap over the turn is still +0.002700. These scales are geometric examples. Their values imply no link to an identity or memory tuning setting.

### Short derivation

Wrap θ to δ in [−30°, 30°). Keep the full angle for labels. The 043 wire fit gives outer radius r/w = √6/(8 cos δ). The absolute components of a panel normal in the turned cube frame, multiplied by r/w, are a permutation of b/4 where

    t = (1 − √3 tan|δ|)/2,     0 ≤ t ≤ 1/2
    b = (1, t, 1 − t)
    Fⱼ = bⱼ + √2 √(bₖ² + bₗ²)        for the other two indices k,l
    maxₐ gₚₐ = [s max(F₁,F₂,F₃) − 2] / (4√3)   for any fixed panel p

The F terms come from the six circles in CUBE.md §2. Each is convex in t, so the largest value occurs at an endpoint. It is 1 + √2 at t = 0. For the other extreme, the branch 1 − t + √2 √(1 + t²) decreases throughout this interval. It bounds the maximum from below and attains that maximum at t = 1/2, where its value is (1 + √10)/2. This gives the second threshold. For any crossing, distance to the panel center is at most w/√24, inside the octagon’s inradius w/2.

## 3 · Watch one opening at s = 0.84

At least one arc is beyond each panel for 28.28005° < θ < 31.71995°. Two are beyond it for 28.80452° < θ < 31.19548°. The limits are rounded. The counts repeat every 60°, while the labels change.

| Relative turn | Outer panel 0, inner lens 2–6 | Arcs beyond | Intersection points |
|---|---|---:|---:|
| 28° | Neither | 0 | 0 |
| 28.5° | −Y circle | 1 | 2 |
| 30° | Both partners | 2 | 4 |
| 31.5° | +X circle | 1 | 2 |
| 32° | Neither | 0 | 0 |

The 28.5° and 31.5° snapshots give the same radius, peak overshoot and crossing count. The crossing arc switches. Reverse the sweep to reverse the order. A snapshot identifies a pose given a labelled reference. Velocity direction needs an ordered pair of observations or an independent motion reading.

**Time depends on playback.** At uniform relative speed the gate is open for 5.7332% of the turn. With the documented ease law θ = p + (30/π) sin(πp/30) in degrees and uniform p, it is open for 33.2658% of playback time. At 15°/s average relative speed, each opening lasts approximately 0.2293 s or 1.3306 s respectively. The same angular interval applies in both cases. Report angular coverage and elapsed time separately.

## 4 · A controlled example for 044

Research 044 reports a mean heading-minus-position AUC difference of +0.000106 at h = 0.75 and n = 104. Its mean absolute paired difference is 0.062382. This motivated a new observation test using the cube. The following is a synthetic angular sampling experiment using the 144-bin spacing from the corridor study. It makes no claim about the source of the archived pyramid results.

Take 144 equally spaced **point samples** of the same relative-angle sweep. For i = 0…143, use θᵢ = 2.5° i + offset. Count crossing arcs per panel.

| Offset | Closed samples | One arc | Two arcs | Fraction open | Mean arcs |
|---|---:|---:|---:|---:|---:|
| 0° | 138 | 0 | 6 | 4.1667% | 12/144 |
| 1.25° | 132 | 12 | 0 | 8.3333% | 12/144 |

One grid samples 30°. The other samples 28.75° and 31.25°. **The means match exactly while the two grids miss opposite parts of the event.** The continuous angular result lies between their open fractions. Use exact crossing angles or integrate inside each bin. Repeat with offsets, finer spacing and both sweep directions. Keep a histogram of Cⱼ and the ordered flag IDs alongside every average.

### One caution about the twelfth harmonic

Distinguish spatial azimuth ψ around a shape from the relative spin angle θ and elapsed time. For a spatial pattern rigidly carried through α, use the 044 sign convention Z′ₘ = exp(−imα) Zₘ. Undo that shift in the co-rotating frame. Leave phase undefined near zero magnitude. The shell, face-on square and diagonal outline admit orders 3, 4 and 6 respectively. Order 12 is compatible with all three.

A second route to order 12 exists even with only a binary gate. For the open fraction D = 0.05733177 at s = 0.84 and six equal windows centered at 30° + 60°k, define the Fourier coefficients of G over uniform relative angle with 1/(2π) normalization. Angles in the integral are radians.

    G₀ = D
    G₆ = −sin(πD)/π       ≈ −0.0570223
    G₁₂ = sin(2πD)/(2π)  ≈ +0.0560999

Thus |G₁₂|/|G₆| ≈ 0.98382 with no square in the calculation. Compare the raw signed gap, its binary threshold, the active arc identity, and the signed A/B contact separately. A peak at order 12 alone cannot identify a common mechanism. A 60° turn repeats the scalar size and exchanges the contacting tetrahedron away from ties. A 120° turn cycles the labels and 360° restores them in the shell frame.

## 5 · Fit this into the existing 044 proposal

| Proposed instrument | What to keep |
|---|---|
| Rotating rings | Compare fixed and co-rotating complex coefficients. A rigid 45° turn reverses Z₄. The nine archived pairs shifted only 0.055°–2.352°. Use a known rigid input as a positive control. |
| Height and sampling | Fix physical ring radii and offset across resolutions. Compare radial, nearest-neighbour and interpolated references. Preserve missing box measurements as missing. |
| Corridors | Freeze the compatible target angles and save their provenance. Read position and heading from one trajectory, preserve per-body order, and retain both paired differences and averages. |
| Cube comparison | Use the existing 043 geometry. Show the gate, arc identity, size, tetrahedron and spatial harmonics on a shared angle cursor. Compare both 144-point grids against the analytic intervals. |

**Later, only if a transfer experiment is wanted.** Use an isolated copy with a declared coupling rule. Replay the same geometry for opposite sender inputs, with no link, always open, geometry-gated and time-shifted gates matched for open duration. Give the receiver no sender labels or gate schedule. Compare receiver-only measurements on fresh paired trials during contact and after disconnection. Shared motion can synchronize readings without carrying a message. Report transfer during contact and persistence after it separately. The earlier 042 portal results and 043 static boundary counts motivate controls. They supply no exchange law here.

## Evidence and handoff

Based on the supplied TriOcta Lab CUBE.md, the 043 placement and inner-arc addenda, and the supplied 044 notebook. The original 043 proof and figure remain useful. This note stands alone.

I reconstructed the circle geometry independently, compared the extrema formula against all 24 arcs at 6,000 angles per 60° sector on one panel at seven scales, and checked both 144-point grids on all three panels. The interval limits came from numerical root finding. The timing calculation inverts the supplied ease law. The 044 archive figures above are reported by Codex. I did not replay its 112,000 rows or run the local TriOcta Lab mesh. The next check is agreement with that mesh, including flag identities and the distinction between one arc and its two intersections.
