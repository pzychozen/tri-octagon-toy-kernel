# Selected two-cycle and the two observation origins

These modules address the cycle selected on the Paper G endpoint
band, its common rotations, and the original first-visit windows. The
between-tick paths are specified reconstructions of a discrete map.

## A sign available throughout a separated region

Write u = x₀ − x₁, v = x₀ − x₂, g for the centroid and r = u/v. Suppose
2‖u‖ < ‖v‖. Each maximizing origin p satisfies

    ((p − g)/v)² = −2(r² − r + 1)/9.

The real part of r² − r + 1 is
(Re r − 1/2)² + 3/4 − (Im r)² > 0. Hence Im((p − g)/v) cannot vanish.
The two solutions have opposite signs. On any closed path in this region
a continuous optimal origin must return to its own starting point.
`CycleSign.returns` proves this implication. The sign is unchanged by
common rotation and translation because both displacements acquire the
same rotation factor.

A continuous choice actually exists throughout this region.
`CycleSelector.pick` uses g + i v √(2(r² − r + 1)/9), taking its square root
only in the open right half-plane. `CycleSelector.realized` gives a continuous
optimal path for each certified loop. This local construction is compatible
with the earlier obstruction to global choice.

## Two reconstructions and a discrete assignment

* `CycleBoxes` uses interval enclosures of the raw input and native output.
  Throughout the segment, the 0–1 real and imaginary differences have
  magnitude at most 1/10, while Re(x₂ − x₀) ≥ 2/5.
* `CycleChord.selected` covers the straight segment and its reverse in the
  native frame and the fixed host gauge. In the quotient the second
  vertex is the conjugate. In the native frame it is the conjugate
  multiplied by the phase of the outgoing anchor. The next native step
  returns exactly. A single fixed common rotation preserves the result.
* `CycleKick` and `CycleStages` also cover the path from each state along
  the straight amplitude displacement to its native prestage, then through
  the simultaneous partial kicks at fixed prestage moduli. During the
  kicks the 0–1 distance stays at most 1/10 + 2/25, while the 0–2 distance
  is at least 2/5. Conjugation and the native common phase carry this
  estimate to the other leg. `CycleStages.family` covers the selected
  endpoint band. It does not assert the same result for every native orbit.
* For the two limiting vertices, `CycleCost.selected` rules out ties in
  squared-distance assignment in either frame using strict positivity
  of the real parts of the two discriminants in the chosen representative.
  `CycleChord.assignment` gives the same cost difference on reversal.
  Consequently the two choices undo each other on the return.

## First visits

`WindowMirror` proves that conjugating the start exchanges the two first
visit tests, with all anchor requirements preserved. In particular the
conjugate Fourier and midpoint starts first enter the reflected box at
197 and 198 respectively. `WindowBounds` provides strict positive tests
and one-coordinate exclusion tests for a general directed interval state.
`WindowExample.spacing` checks the rational witness directly from all six
coordinates. Its first visits are 0 to U+ and 3 to U−. The conjugate gives
3 to U+ and 0 to U−. The calculation holds for |μ−1/200| ≤ 2⁻¹⁴²⁴ on the
certified host. Thus conjugacy alone cannot imply adjacency of first visits.

`WindowOther.both_faces` certifies the other two U+ visits and combines
the four launches with both first-window tests on the same parameter interval.

| Initial state | First U+ | First reflected U+ |
| --- | ---: | ---: |
| Fourier | 197 | 196 |
| Conjugate Fourier | 196 | 197 |
| Second-site midpoint | 198 | 199 |
| Conjugate midpoint | 199 | 198 |

The seven Cycle modules contain 53 named proofs. The four Window modules
contain 29. Counts include explicit supporting lemmas.
