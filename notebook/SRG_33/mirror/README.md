# Where the mirror sits

**SRG Paper III · Addendum B**
Hilmir Frímann Halldórsson • 1 January 2027

[Read the six-page paper](addendum_B.pdf) · [Source](addendum_B.tex) · [Lean results](../../../lean/SRG_IIIB.md) · [Full series](../README.md)

[From lattice points to zeros](Lattice_Points_to_Zeros.pdf) is the original three-page illustrated note. [Cover](Lattice_Points_to_Zeros.png) · [Original replay archive](Lattice_Zeros_Replay.zip). The initial run used 16 shells through height 16. The wider run uses 18 shells through 18. The separately supplied PDF is used here. Its archived counterpart has different file bytes, with identical extracted text and matching rendered pages.

[Download the one-cell experiment](Spectral_Mirror.html) and open it locally. Choose **Shift one cell**, then **Move the observer too**. The auxiliary zeros return to their original positions. The reviewed copy clears the old observer marker before each redraw. The displayed zeros are those of an explicitly chosen interpolation at the initial step. The update history is checked separately.

## What the tests resolve

* The reflection and the shift in the rank-24 Eisenstein example give $12-(s+11)=1-s$. The second reflection removes the extra factor in the strip. The period-22 proof recovers the classical zeta functional equation with a separate continuation and growth argument. The symmetry pairs zeros and allows a pair away from the fixed line.
* [Independent contour calculation](contour/README.md) · [Data](contour/results.json). The full unit strip through height 32 contains four zeta zeros and nine zeros of the normalized discriminant L-function. Each symmetric box contains exactly one zero. Both individual lattices have off-axis Epstein zeros in their own weight-12 coordinates. A whole interval of positive mixtures has an off-axis pair in the central unit strip. These examples preserve modular reflection and change the arithmetic inputs.
* [Observer and reference column](observer/OBSERVER.md) · [Necessary phase distribution](observer/PHASE_MEASURE.md). Translation of the field and translation of the reference have distinct effects. A signed quadrature suffices for the chosen two-cosine family. The observer note links earlier work on temporal origin, Z-method and coherent phase recovery.
* [Gram proof and limitations](gram/GRAM.md) · [Directed interval results](gram/results.txt). The classical real Toeplitz form is positive definite through order 66, which uses lags 0 to 65. For the two off-axis controls the Schur test fails at lag 3 and the individual test at lag 5. A second control first fails at 65. Any all-order shift realization must be infinite dimensional. Bounded sources with fixed overlapping differences are excluded.

The finite calculations do not establish an all-height zero theorem or a prime bound. The local prime bound for the classical cusp form is known by Deligne. Questions about all of its global zeros and about generalized local temperedness have different hypotheses. A proposed physical connection to observer clocks needs an independently specified observation rule.

## Replay

Use Command Prompt from this directory with Python 3.11 or later and assertions enabled. The independent observer check and the integer Gram extension use only the standard library. The contour and determinant checks use python-flint 0.9.0. The off-axis numerical comparison and FFT use mpmath 1.3.0 and NumPy 2.x.

~~~cmd
conda activate torment
python -B observer\observer_checks.py
python -B gram\gram_bounds.py ..\shells\certificate\enclosures.json --extend
python -B contour\count.py
python -B crosscheck.py
python -B gram\determinants.py
~~~

Compare the first three outputs to [the observer values](observer/observer_results.txt), [the Gram bounds](gram/results.txt) and [the contour JSON](contour/results.json). For the extension keep the matching [integer certifier](../shells/certificate/certify.py) beside the JSON. The extension recomputes one further coefficient and compares the earlier prefix. The original certificate is unchanged.

The 36-shell cross-check reads [the rescaled octad and Leech counts](../shells/independent/theta/shells.csv) from Addendum A. It uses Euler–Maclaurin and gamma functions at three test inputs. The discrepancies in this floating-point comparison are below $10^{-48}$. The FFT part compares 25 snapshots, including the initial one. Errors near machine precision vary by platform. The separate determinant replay starts from a built-in zeta Taylor expansion at 2 and uses two ball precisions. The independent integer derivation uses neither a zeta evaluator nor a list of zeros.

To reproduce the original illustration, extract the original replay archive into a writable directory and follow its README. The scripts there regenerate their output files. For the six-page paper the vector figures are bundled. To redraw them run **python -B figures.py** with ReportLab and Windows Arial. Run **tectonic --untrusted addendum_B.tex** in this directory using the same fonts as Paper III.

## Analytic inputs and attribution

The analysis starts with even unimodular theta transformation, the weight-12 basis, the cotangent partial-fraction expansion and the Bernoulli evaluation at 12. See [Dolgachev, Lecture 7](https://websites.umich.edu/lagarias/678books/modbook121020.pdf#page=78) and the [coordinate derivation](../shells/independent/theta/DERIVATION.md). For continuation, use [Euler–Maclaurin and the Euler product](https://dlmf.nist.gov/25.2), [Bernoulli values](https://dlmf.nist.gov/25.11.E14), [gamma duplication](https://dlmf.nist.gov/5.5.E5) and [vertical asymptotics](https://dlmf.nist.gov/5.11.E9). No zeta reflection or list of reflected zeros is used to infer the product reflection. The separate all-order equivalence uses the classical order-one completion and its Hadamard expansion. The real-axis obstruction uses the [digamma asymptotic](https://dlmf.nist.gov/5.11.E2) and absolute convergence at the right.

Hilmir proposed the geometric and observer questions. The initial mirror, controls and finite experiments were developed with ChatGPT. The reviewed paper, extensions, independent checks and formal work were prepared with Codex. The original targets and sample results were disclosed in advance. The calculation through 32 is independent of the original contour implementation. Sources for related work on generalized Li sums, phase retrieval and Epstein zeros are given in the individual notes. No claim of priority is made.
