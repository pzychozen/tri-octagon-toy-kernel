# Counting walks with identical line totals

[Study](README.md) · [Direct enumeration](source/check.py) · [Independent formula check](verify.py)

**Question.** Fix the starting sector in the labelled contrast geometry. Require exactly $2r$ crossings of each of the six unoriented lines, with $r\ge1$. How many ordered E/M words have signed winding $w$?

An E/M word and its initial sector determine every step because the two outgoing boundaries have different labels. We count sequences with a fixed start. Rotating or reversing a sequence can give another counted sequence. This is a combinatorial population, with no assumption of uniform physical likelihood.

## Formula

Put $p=r+w$ and $q=r-w$. For $|w|>r$ the count vanishes. Otherwise

$$
\boxed{C_r(w)=\frac{\binom{2r}{p}^{6}}{(2r)^5}
 \sum_{i=0}^{5}p^i q^{5-i}.}
$$

Terms with exponent zero equal 1, including at the two extreme windings. At $r=2$ the formula gives

| Winding | −2 | −1 | 0 | 1 | 2 |
|---|---:|---:|---:|---:|---:|
| Words | 1 | 1,456 | 8,748 | 1,456 | 1 |
| Remaining events | 24 | 12 | 0 | 12 | 24 |

The sum is **11,662**. The only two tours of all 24 lifted marks are the two alternating words. At $r=3$ the central count alone grows to 12,000,000. The formula uses six terms even when listing the words is impractical.

## Derivation by the final departure from each vertex

Identify opposite sectors temporarily to get a cycle with six vertices and one edge per line. Each line test changes sign at every crossing. Since all six counts are even the final signs are the initial signs, and their common region is one angular sector. The full twelve-sector path therefore closes. In the projected cycle conservation implies that the excess of forward over backward traversals is constant across edges. Its sum is $12w$, so each excess is $2w$. Every edge has exactly $p$ forward and $q$ backward traversals.

Give parallel traversals different labels. At each vertex order the $2r$ outgoing labelled edges by when they are taken. Starting at the root and always using the next edge in the list reconstructs the tour.

The last exits at the five nonroot vertices must form a directed tree toward the root. A cycle of last exits would require strictly increasing last exit times around that cycle. Conversely such a tree suffices. Balance forces any premature stop to occur at the root. If unused edges remained, their incoming and outgoing counts would balance at each vertex. Any vertex with unused outgoing edges would still have its final tree edge unused. Following the tree would lead to an unused outgoing edge at the stopped root, a contradiction.

The underlying tree omits one edge of the six-cycle. The six choices require respectively $i=0,\ldots,5$ forward edges and $5-i$ backward edges, hence the sum of $p^i q^{5-i}$ choices for labelled final exits. The outgoing list at the root has $(2r)!$ orders. Each other list has $(2r-1)!$. Finally forget the artificial labels by dividing by $(p!q!)^6$. The resulting expression simplifies to the displayed formula. In the extreme cases, edges with zero multiplicity supply no choices and the unique fully directed tour remains.

This derivation is separate from the Lean proofs. The code rechecks all 11,662 words using the crossed boundaries modulo 24, and the supplied script checks them by sector recursion and by exhaustive traversal.
