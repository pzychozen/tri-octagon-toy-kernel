# Separation of the six individual openings

[OpeningClearance.lean](TriOctagon/OpeningClearance.lean) · [Circle and opening definitions](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_ROUTE_SIX_OPENING_CORRESPONDENCE/publication/v0.1/sections/02_model.tex#L34) · [ROUTE-04](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_ROUTE_SIX_OPENING_CORRESPONDENCE/publication/v0.1/sections/05_separation.tex#L66) · [Radical certificate](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_ROUTE_SIX_OPENING_CORRESPONDENCE/publication/v0.1/sections/08_appendix.tex#L1)

In `TriOctagon.Opening`, a point consists of a horizontal complex coordinate and a signed height, measured from the common centre. The distance is the Euclidean square root of the sum of horizontal and vertical squared differences.

`opening_clearance` covers an individual broken boundary consisting of the tip-to-elbow and elbow-to-tip segments. It also covers its convex hull. The result allows arbitrary azimuths for those three vertices and for the carrier, which includes the registered azimuths. The signed lower offset has absolute value at most the half-height, covering both hands. In the upper half the offset drops out. Positive width scales the complete centred geometry.

- `vertex_cap` and `cap_convex` give the fixed-sign envelope on the actual hull. `hull_envelope` converts it to the absolute-height bound. Mixing opposite heights in a single hull would invalidate this step.
- `carrier_gap` and `separator_bound` bound the separator on the circle and its change over any Euclidean displacement. `certified_ratio` checks the strict rational margins by bounding the radicals.
- `pointwise` bounds every pair at physical width. `opening_clearance` passes this bound to the infimum of distances, separately for the opening and its hull.

The conservative clearance is at least $w\Delta_*/L_*$, which is strictly larger than $23107w/389000$ and hence $0.0594w$. The estimate does not claim an optimizing pair, an aperture interaction or an arrival time.
