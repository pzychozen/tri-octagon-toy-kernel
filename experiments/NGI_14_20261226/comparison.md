# Which symmetries survive the choice of observer?

[Independent count and projection code](projection.mjs) · [Sampled geometry](projection.csv) · [Folder that prompted the check](https://github.com/ultranetcommand-neo/logos-invariant/tree/main/research/itzhak-bars)

I examined the three-page guide and the journal paper stored in the linked directory, checked the specific 13-dimensional formula in the original source and followed up on invariants. The folder also indexes ten papers. This is a targeted comparison. The remaining bibliography is outside this comparison.

## Three different statements

1. An antisymmetric tensor of rank \(k\) on 13 coordinates has one independent entry for each choice of \(k\) distinct indices. For \(k=2,3,6\), the original paper gives 78, 286 and 1,716. These total 2,080. [Bars, Deliduman and Minic, Eq. 10, page 4](https://arxiv.org/pdf/hep-th/9904063v1#page=4).
2. The guide uses the same subset sizes to count faces on a Euclidean simplex and then projects their centroids onto one edge. Its 37 sites are equally spaced samples on a line. Its six-site selection and the resulting 6,666 are choices of the authors of that comparison. The guide itself marks the selection as retrospective. [Reading guide, pages 1 and 3](https://github.com/ultranetcommand-neo/logos-invariant/blob/main/research/itzhak-bars/Bars_Reading_Guide.pdf).
3. The clock has 37 spatial sites across two folded shells and the center. Its 666 unordered pairs come from \(\binom{37}{2}\). In the triangular dot construction the same integer is \(1+\cdots+36\). A grid of points and a set of candidate pairs can have the same cardinality while carrying different distances and incidence rules. [NGI 12 geometry](../NGI_12_20261226/geometry.mjs).

## Reproducing the guide

Give the two ends of a simplex edge coordinates 0 and 36. Equidistance puts every other vertex at 18 under orthogonal projection onto the edge line. A \(k\)-vertex subset with just the left or just the right endpoint has centroid at \(18\mp18/k\). The two extreme counts are each \(\binom{n-2}{k-1}\). Both endpoints or neither put a centroid at the midpoint, with multiplicity \(\binom{n-2}{k-2}+\binom{n-2}k\).

| Number of vertices | 9 | 12 | 15 | 18 | 21 | 24 | 27 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 13 | 11 | 55 | 462 | 1,024 | 462 | 55 | 11 |
| 12 | 10 | 45 | 252 | 596 | 252 | 45 | 10 |

The 13-label case has 528 to either side. The illustration with ten triangles sharing an edge uses **12** vertices. Keeping all 37 edge samples on the 13-vertex version gives \(37+11(666)=7,363\). The six retained sites in the 12-vertex comparison give \(6+10(666)=6,666\). There are changes in both the number of vertices and the edge filter.

## Is that projection already present in the clock?

For each candidate axis through two sites \(a,b\), I projected every other site \(p\) to \(36(p-a)\cdot(b-a)/\|b-a\|^2\). I tested the premise of the simplex argument on the entire 37-site set. This requires 35 midpoint hits.

At relative angles 0 through 359 degrees by 1 degree and size parameters 0.78, 0.84, 0.885 and 0.99, the maximum was **5 of 35**. None of the 959,040 pair and pose combinations met the premise. The midpoint tolerance was \(10^{-8}\) in projected coordinate units. The CSV reports the best count, one maximizing pair and the number of individual projections onto any of the six off-center sites summed over all axes per pose. It does not count those coincidences as communication. This sweep leaves open other angles and smaller subsets.

## What is worth taking across?

The physics paper supplied in the folder studies local scale symmetry and the relation of higher-dimensional coordinate transformations to transformations in the lower-dimensional theory. It does not give a clock storage law. [Bars and Singh, 2024](https://arxiv.org/pdf/2405.05510v2). An earlier article in the index compares quantities that remain invariant across several descriptions. [Araya and Bars, section VI](https://arxiv.org/pdf/1311.4205v2).

A useful question here is narrower. What changes when a new reader becomes available? The two groups of old phase differences identify no absolute group bearing. Adding one cross-group measurement makes the relative offset visible, while a common global rotation still cancels. The spring drive identifies only the counter residue modulo four. Reading the counter itself gives access to a separate ternary choice. These distinctions are directly testable in the [reader experiment](relay/README.md) and [observer comparisons](observers.csv). Nothing in this construction requires postulating extra time dimensions or equating a physical gauge redundancy with stored information.
