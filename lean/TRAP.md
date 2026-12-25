# Weighted stability on the full M3 box

[Paper G, theorem M3](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex#L306) · [Saved endpoints, center and weights](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/evidence/branch/submitted/sources/m3_accepted_support.json)

Run `lake build TriOctagon.CaptureTrap`. `CaptureTrap.pinned` combines the [certified host and multiplier](CRITICAL.md) with a new proof for the original closed five-dimensional \(U_+\). It gives strict self-inclusion for \(\widehat F^2\), the weighted bound

\[
d_r(\widehat F^2x,\widehat F^2y)\le \frac{4789}{5000}d_r(x,y),
\qquad d_r(x,y)=\max_i\frac{|x_i-y_i|}{r_i},
\]

and a unique fixed point of the squared quotient map on this box. The quotient map sends this point to its distinct reflection. This complements the independent trajectory calculation from the normalized Fourier input.

[CaptureGrid](TriOctagon/CaptureGrid.lean) uses the transcribed `Up` endpoints, `centers` and `positive_weights`. Lean recomputes the two derivative enclosures, their product and the center error. No saved derivative, image or row bound is required. The first image is enclosed using a mean-value estimate around the original center. This step matters because the second derivative matrix must be evaluated on a set containing the actual first image.

[CaptureSlope](TriOctagon/CaptureSlope.lean) handles the small differences between independently rounded box endpoints and weights. Every point of the closed box is at weighted distance at most \(1.000001\) from the center. A weighted radius of \(0.999\) lies strictly inside. [CaptureBounds](TriOctagon/CaptureBounds.lean) links the arithmetic to the quotient derivatives at every point of every segment in this box.

[CaptureTrap](TriOctagon/CaptureTrap.lean) bounds the two-step center error by \(1/30\) of each weight. Since \(0.9578\cdot1.000001+1/30<0.999\), the whole closed box maps into its interior. The independent exchanged-root proof supplies existence. The weighted contraction excludes any second fixed point in the box. These deliberately conservative estimates do not certify every smaller numerical margin printed in the paper.
