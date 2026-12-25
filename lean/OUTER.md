# Outer envelope along the closed A–B interval

[Primary paper](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/TRIOCTAGON_OUTER_ENVELOPE_COMPANION/publication/v0.1/main.tex) · [Ridge closure](RIDGE.md) · [Main classification](TriOctagon/OuterEnvelope.lean) · [Transition](TriOctagon/OuterTransition.lean)

Let \(x=t/w\), with \(w>0\). The interval runs from \(A=1/2\) to \(B=(1+\sqrt2)/2\). The interior event is at \(T=3(\sqrt2-1)/2\), or \(t=3h\) in the paper's scale. From this directory, run `lake build TriOctagon.OuterTransition` to check the complete chain.

| Region | Distinct positions | Edges | Maximal facets | Triangles | Quadrilaterals | Hexagons |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 18 | 48 | 32 | 32 | 0 | 0 |
| (A,T) | 42 | 96 | 56 | 36 | 18 | 2 |
| T | 42 | 84 | 44 | 24 | 12 | 8 |
| (T,B) | 42 | 90 | 50 | 24 | 24 | 2 |
| B | 18 | 36 | 20 | 8 | 12 | 0 |

## From the shell to every supporting plane

- [OuterLines](TriOctagon/OuterLines.lean) proves `bijective`, `coordinate` and `sphere`. Each of the 42 labels corresponds to the centered material position \(\mathrm{Meetings.position}(2x,i)-\mathrm{axis}\) of squared radius \(1/3+x^2\). The chart conversion in `OuterEnvelope.restore` undoes the integer scale and the factor of \(\sqrt3\) on the second coordinate. At A and B, `reduced_eq` gives equality of position sets with the corresponding 18-point lists.
- `OuterTransition.surrounds` and `normalize` prove that each nonzero supporting normal has positive support value for \(x>0\). This justifies level-one normalization. A maximal facet has a spanning active set, equivalently a two-dimensional support face.
- [OuterData](TriOctagon/OuterData.lean) gives candidate point segments, planes and sorted active label sets. [OuterSigns](TriOctagon/OuterSigns.lean) checks the exact signs of \(a+b\sqrt2\). With \(0<u<1\) the interpolation parameter, each offset and residual is expressed in the basis \((1-u)^3,(1-u)^2u,(1-u)u^2,u^3\). Nonnegative coefficients with at least one positive coefficient give strict positivity throughout the open interval. All-zero coefficients certify incidence. The three special parameter values have separate constant certificates.
- Lean evaluates every support and incidence check by kernel reduction. [OuterInventory](TriOctagon/OuterInventory.lean) uses the [closure proof](RIDGE.md) (OUTER-02) to obtain completeness. `Inventory.enumeration` gives a bijection with actual normalized facets and `Inventory.distinct` separates the positions. The certificate data need no trust in the software that found the candidates.
- For OUTER-01, `OuterEnvelope.classification` counts the actual positions and maximal facets. `first`, `event`, `last`, `inventory_eq` and `unique_interior_partition` establish constant labelled inventories on each open interval with a single intervening change. [OuterCases.sizes](TriOctagon/OuterCases.lean) verifies the size breakdown. `value_of_event` translates the event to physical units.

## What changes

For OUTER-03, `OuterTransition.patches` finds 38 persistent facets and six changing patches. `fold_equation` identifies their generating actions with a 120° rotation and reflection in the horizontal plane. The representative event hexagon has zero-based labels \(8,16,19,31,32,40\) in `OuterLines.table`. Each label list records incidence only. `regrouping` checks that each hexagon replaces two triangles and a quadrilateral, then splits into two quadrilaterals. `edge_iff` connects a pair in two different facets to a geometric supporting side. `edge_counts`, `event_intersection` and `edge_intersection` give the edge totals and the exact intersection at T, with 12 edges lost and 6 gained.

For OUTER-04, `OuterEnvelope.no_ten` excludes ten distinct positions on a maximal facet everywhere on the closed interval. The result concerns the outer convex envelope of the material positions, with coincident labels counted once. It makes no statement about arbitrary internal sections or the time dynamics.
