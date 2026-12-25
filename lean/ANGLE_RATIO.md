# A lower bound for the angular denominator

[Paper F, Appendix D](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_F/PAPER_F_PUBLICATION_v0.2.md) uses the same slow factor in two complex coordinates. A bound on the unscaled difference alone may be useless as that factor goes to zero.

[AngleRatio](TriOctagon/AngleRatio.lean) supplies the following implication for F-02 and ATLAS-F-01.

1. At a point with nonzero slow factor w, an error bounded by M qʲ |w| becomes at most M qʲ after division. At zero, a continuous extension of the normalized coordinates inherits the estimate by a punctured limit.
2. Suppose the two normalized errors satisfy this estimate throughout a common domain with M ≤ 1/4 and 0 ≤ q < 1. If the limits obey |N| ≤ 1/4 and |D − 1| ≤ 1/4, then |D| ≥ 3/4 and every approximating denominator has modulus ≥ 1/2.
3. The quotient error is at most 3 M qʲ. This gives uniform convergence. For holomorphic approximants on an open complex parameter domain, every fixed order of derivatives converges locally uniformly there.

The constants are sufficient bounds for this proof. Establishing the small chart for the particular map, its two scaled remainder estimates, the extension through zero and the passage from this quotient to the paper's phase increments remain separate obligations. See [the angular estimates](ANGULAR.md).
