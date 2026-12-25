# Convergence under the 800-update RETURN schedule

[Exact-real schedule](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_ATTRACTOR_DYNAMICS/publication/v0.1/sources/CA04/CA04_FINITE_COUPLING_ANALYSIS.md) · [Archived inputs](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_ATTRACTOR_DYNAMICS/publication/v0.1/sources/CA04/CERTIFICATE.json)

Run `lake build TriOctagon.TubeConclusion`. The main result is [`Tube.return_map`](TriOctagon/TubeConclusion.lean). At \(\alpha=1/32\), all five indexed starts enter the same attracting rectangle in the first block. Successive blocks converge to its unique fixed point. The smaller rectangle contains that very point. This uses a repeating drive, with the state carried across each boundary. The indefinitely advancing fading clock is a separate experiment.

## What was recomputed

[The original box tests](CA04.md) use the tighter coefficients from the archived certificate. The new proof keeps the exact center and radii, and derives a different sufficient set of bounds directly in Lean. Neither the saved derivative arrays nor the saved final enclosures of the five launches enter the proof of `return_map`.

| Check | Bounds used here |
|---|---|
| Center displacement in either coordinate | at most \(10^{-9}\) |
| First derivative row on the larger rectangle | absolute entries at most \(10^{-9}, 10^{-9}\) |
| Second derivative row on the larger rectangle | absolute entries at most \(0.008, 0.95\) |
| Contraction factor used on both rectangles | \(0.96\) in the unweighted maximum norm |
| All five launches after 800 updates | \(0.366\le c\le0.3661\), \(0.03\le v\le0.21\) |

The last row is a common outer enclosure. The five actual images occupy a smaller range. The reduction to a single enclosing box loses individual precision and preserves the entry test.

## Proof route

1. [ReturnClock](TriOctagon/ReturnClock.lean) proves enclosures for one elementary tick and builds arbitrary frames by doubling and addition. It checks \(H(n/10)/320\) at the correct frame.
2. [TubeSurface](TriOctagon/TubeSurface.lean) and [TubeMap](TriOctagon/TubeMap.lean) relate the actual remapping to the two-coordinate calculation with \(r=1+c/2\), \(z=\sqrt{1-c^2}/2\), and half-angle coordinate \(v\). The guards cover positive denominators, the azimuth pole and the real square-root domains.
3. [TubeStart](TriOctagon/TubeStart.lean) uses the original three Cartesian components of each input with common denominator \(2^{55}\). It checks frame zero before switching to the surface chart. No exact surface membership is assumed of the rounded input coordinates.
4. [TubeCheck](TriOctagon/TubeCheck.lean) uses kernel reduction for 25 derivative segments of 32 frames each, ten value segments for the center and ten for launch entry. The launch pass starts at frame one and its first segment contains 79 updates. [TubeJoin](TriOctagon/TubeJoin.lean) validates every handoff. The derivative pass carries the original two tangent directions through each boundary. [TubeJet](TriOctagon/TubeJet.lean) checks Newton square-root candidates by the exact integer inequalities.
5. [TubeBounds](TriOctagon/TubeBounds.lean) proves both strict inward tests and the contraction inequalities. [TubeAttraction](TriOctagon/TubeAttraction.lean) identifies block iteration with the original schedule and lifts convergence to Cartesian space.

6. [TubeOrbit](TriOctagon/TubeOrbit.lean) proves that for each fixed offset j, the states of all five launches at times 800n + j converge to frame j of the same periodic response. This also covers the motion between block boundaries.

The result is local. It neither classifies other initial conditions nor establishes a least period or bit-for-bit reproduction of a floating-point run.
