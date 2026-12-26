# 33, 37 and 666 in the Tri-Octagon

[Interactive comparison](Simplex.html) · [Mesh and simplex check](verify.mjs) · [Seam and face enumeration](seams.mjs) · [BV19 recount](recount.py)

**The nested geometry admits an exact 216 out of 666 construction.** The strongest evidence for that statement is a direct enumeration of the three seams and their neighbors. I chose which pairs to count after seeing the target numbers. The historical BV19 fraction comes from a separate experiment. Nothing in the recorded BV19 rule assigns a query to one of these geometric pairs.

## The shared edge in the image

A regular simplex of dimension d has d+1 vertices. Each edge lies in d−1 triangles, one for each remaining vertex. The image uses 13 vertices, C(13,2) = 78 edges and C(13,3) = 286 triangular faces in dimension 12. The eleven triangles through CD have only CD in common pairwise in the simplex. Apparent intersections in a projection do not identify dots in the original space.

Put m points along each side including both endpoints, and fill every row of the triangular lattice. A face contains m(m+1)/2 points. Removing the shared row leaves m(m−1)/2. With k triangles sharing just that edge,

    X(m,k) = m + k m(m−1)/2.

For m = 37 the increment is 666. If n counts additions after the first face, k = n+1 and the user's X = 37 + (n+1)·666 is exact. In the image n = 10, k = 11. If n instead means simplex dimension, k = n−1. The simplex dimension sets k. The rendering resolution sets m.

| Points per edge | Per triangular grid | Extra per face | Union for 11 faces |
|---:|---:|---:|---:|
| 32 | 528 | 496 | 5,488 |
| 33 | 561 | 528 | 5,841 |
| 37 | 703 | 666 | 7,363 |

The [verifier](verify.mjs) builds the unions with 13-component integer barycentric coordinates, independently of the formula. The visual mapping assigns every off-edge dot in row j to the pair (i,j), 0 ≤ i < j ≤ 36. This is a bijection after labeling. It does not preserve distances or transform the folded shell into a simplex.

## Why the model has an actual 32

* [The welded shell](../../../lean/TriOctagon/Shell.lean#L51) has 24 panel corner occurrences, 18 different vertices, 21 edges, 3 shared seams, 3 octagons and 2 nine-edge rims. One octagon pair meets along each seam.
* [At extension A](../../../notebook/045_Science_Atlas/RESEARCH.md#L46), x = t/w = 1/2. Each of the 21 supporting lines gives two exits. Their 42 labels yield 18 new positions. Including the 18 original vertices gives 36 vertices in the split graph and 63 real segments. Its filled convex hull uses only the 18 new exposed vertices.
* The [A hull](../../../lean/OUTER.md#L5) has 18 vertices, 48 edges and **32 triangular facets**. For a closed triangular polyhedron, 3F = 2E and V−E+F = 2 give F = 2V−4 = 32. I also parsed all [32 actual triples](../../../lean/TriOctagon/OuterData.lean#L80) and found exactly two triangles at every edge. For example, (0,2,4) and (0,2,5) share (0,2).
* With 37 points per side the two facets on one A edge contribute 37 + 2×666 = 1,369 points. Subdividing the whole A surface without double-counting any edge gives 18 + 48×35 + 32×35×34/2 = 20,738. A shared-edge fan of eleven triangles is a different incidence pattern.
* Just beyond A the hull acquires **36** triangles, 18 quadrilaterals and two hexagons. It then has 42 vertices. The [classification](../../../lean/TriOctagon/OuterEnvelope.lean#L208) keeps each regime separate.

## The March relationship

The March dialogue and date are from Hilmir’s supplied addendum. I checked the arithmetic and local research independently. I did not have an authenticated transcript of that conversation. For the supplied normalization,

    (4/3)·24 + 1 = 32 + 1 = 33
    3(3 + 8) = 33
    24 + 9 = 33
    33 + 3 + 1 = 37.

There is an exact way to see why these counts meet here. At A, F = 2V−4, with V = 18. The split graph has 2V sites, so adding its center gives F+4+1 = 32+1+3+1 = 37. There are also 36 sites in the nested display before marking the center. These two configurations have different coordinates. Neither uses a 33rd triangular facet.

The match between the numerical factor 4/3 and the hull count alone cannot derive an SU(3) representation. In the same spirit, the 24 material corners and nine points on one rim overlap in their underlying geometry. Their sum counts labeled roles unless distinct entities are specified.

With φ = (1+√5)/2 and e the base of the natural logarithm,

| Expression | Value |
|---|---:|
| πeφ | 13.817580227176492 |
| 3 + (33+1)/π | 13.822536130248883 |
| Absolute difference | 0.004955903072391 |
| Relative difference against πeφ | 0.0358666495% |
| 33/π | 10.504226244065093 |

Solving for the exact numerator gives π(πeφ−3) ≈ 33.9844305713, so 34 is the nearest integer. The historical [frequency calculation](../../../notebook/038_SRG_Operators_and_Seeds/checks.md#L76) uses πeφ. Replacing it with the approximation would change its predictions. The graph multiplier [1−3g](../../../notebook/039_Exchange_and_Half_Turn/README.md#L75) gives an exact half-turn at g = 2/3 and −1.0004 at g = 0.6668. The integer 666 supplies neither of those coupling values.

## A new pair count using the welded seams

The [two shells](../../../notebook/TriOcta_Lab/README.md#L119) each have 18 vertices. For the aligned 0.84 copy the two sets are disjoint. Include their common center as one marked site. The actual display has 21 + 21 panel edges. If all 37 sites are available for unordered comparisons, there are C(37,2) = 666 possible pairs.

The original three edges shared between octagons give the following sets. I took each seam’s two endpoints and their immediate neighbors along panel edges. No fitted angle, coordinate tolerance or clustering parameter is needed.

| Welded seam | Vertex IDs in its neighborhood |
|---|---|
| 0–7 | 0, 1, 6, 7, 15, 16 |
| 3–4 | 2, 3, 4, 5, 8, 13 |
| 10–11 | 9, 10, 11, 12, 14, 17 |

All three neighborhoods are disjoint and together contain every vertex. Each of the 18 outer vertices has 6 inner partners in its own group and 12 in the other groups. Counting by the outer endpoint counts each inter-shell pair once.

| Pair category | Count |
|---|---:|
| Within either shell | 2×C(18,2) = 306 |
| Between shells, same seam group | 18×6 = 108 |
| Between shells, different seam groups | **18×12 = 216** |
| To the shared center | 36 |
| Total | **666** |

There are 3×2 ordered choices of different seam groups, and 6 choices of vertex on each side. That makes 3×2×6×6 = 6³. The corresponding fraction is 216/666 = 12/37. This partition follows from the mesh once the comparison convention is chosen. Many other valid conventions exist. Excluding the center gives 216/630, restricting attention to inter-shell pairs gives 216/324 = 2/3, and counting only actual panel edges gives zero inter-shell edges. No added pair here conducts a signal.

## What BV19 counted

I recounted run 0 (private input excluded) and run 1 (private input excluded) with the native family mask and selector comparison from the original analysis (external). In each 200-episode run the first **32 baseline episodes plus the first acquisition** had no eligible bank, then one episode had a single eligible bank and the remaining 166 had both.

    2 × (33×0 + 1×1 + 166×2) = 666 qualified bank queries
    2 × (54 + 54) = 216 changed dominant-band selections.

Run 0 qualified 166 and 167 queries by bank. Run 1 qualified 167 and 166. Each bank changed selection 54 times in each run. BV19’s findings (external) say those changes altered numerical responses and changed zero predicted outcomes relative to the branch-frozen control. The selector comparison is paired within a bank and query. The queries are not independent trials.

The same integer ratio has two verified constructions. A mechanistic claim would require a pre-specified map from a query to a vertex pair, plus a new prediction that survives changing the episode schedule. The current evidence contains no such map. Neither NGI 11 nor the kernel was tuned to these numbers.

## Reproduction

The two geometry checks use files included in the checkout. From this directory in Command Prompt, run

~~~cmd
conda activate torment
node verify.mjs
node seams.mjs
~~~

The historical BV19 recount is optional. Its two external result arrays are excluded from the repository. To repeat that comparison, provide a directory containing `run0/arrays.npz` and `run1/arrays.npz` with the original `probe_valid` and `probe_selector` fields. The script requires NumPy.

~~~cmd
python -B recount.py PATH_TO_BV19_RESULTS
~~~

All checks are read-only. The Lean files are existing source evidence. This comparison adds no Lean theorem and does not rebuild or change the public repository.
