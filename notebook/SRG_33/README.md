# Three starts, one observable height

On a circle with a split diameter, the height above the split is the square root of the product of the lengths on either side. Both lengths must exceed one and leave remainder one upon division by eight. The first height with exactly three ordered representations is **33**.

| Left | Right | Height | Squared height after adding 8 on both sides |
|---:|---:|---:|---:|
| 9 | 121 | 33 | 2193 |
| 33 | 33 | 33 | 1681 |
| 121 | 9 | 33 | 2193 |

Even an experiment that treats both sides alike can tell the middle start apart. What would keep the three starts indistinguishable forever?

## Further geometry

[Four phases and 309](../geometry/309/README.md) · [Why 441 and 900 go together](../geometry/441/README.md) · [The two optimal origins](../geometry/vesica-g/README.md) · [The 3B clock and the octagon](../geometry/exchange/README.md) · [From three octagons to two twelves](../geometry/zeros/Twelves.md) · [Rank, span and the all-step counting formula](../geometry/zeros/Span.md) · [Which walks visit every mark?](../geometry/families/README.md) · [All eight labs and Lean verification](../geometry/README.md)

## Paper III and its supplements

[When two radii first share a height](sharing/paper_III.pdf) · [Source](sharing/paper_III.tex) · [Download the offline explorer](sharing/explore.html) · [Lean coverage](../../lean/SRG_III.md)

Paper III allows any number of starts and asks for the earliest meeting of two distinct radii. At step four, a four-start event precedes the first triple. At step eight, the two stopping rules agree. Among all integer steps greater than one, eight alone places the first shared height at rank 24. The previous summit, 25, divides the sweep into twelve levels through 25 and twelve more through 33.

[Addendum A • Shells, signs and spectral tests](shells/addendum_A.pdf) · [Source](shells/addendum_A.tex) · [Coordinate derivation](shells/independent/theta/DERIVATION.md) · [Spectral tests](shells/independent/spectral/FIRST_PASS.md) · [Interval certificate](shells/certificate/CERTIFICATE.md)

At the comparison scale, the signed second shell gives −24. Equal weighting of three octads and the historical Gray labelling give two angular classes worth −12 each. A map between those classes and the two height bands remains open. The classical 65 by 65 moment matrix is positive definite by a finite integer calculation. Neither the Riemann hypothesis nor generalized Ramanujan follows.

[Addendum B • Where the mirror sits](mirror/addendum_B.pdf) · [From lattice points to zeros](mirror/Lattice_Points_to_Zeros.pdf) · [One-cell experiment](mirror/Spectral_Mirror.html) · [Reproduction and original replay](mirror/README.md) · [Lean coverage](../../lean/SRG_IIIB.md)

The lattice reflection and a shift by eleven recover the zeta mirror at one half. The independent interval calculation isolates thirteen zeros of the two targets through height 32. Individual lattice transforms also give counterexamples to a stronger inference from positive shell counts. The observer and Gram tests specify what the measurement loses.

### Addendum D · Moving weights and arithmetic correlations

[Paper](addendum_D/addendum_D.pdf) · [GPU comparison](addendum_D/scale.html) · [Results and replay](addendum_D/README.md) · [Lean coverage](../../lean/SRG_IIID.md)

On a second trained-reader replay, six readings suffice to reject all four pairs under preservation of their instantaneous similarities. The separate positive moment model has an explicit interpolation error. Retaining its original infinite tail forces a raw lag error above 0.0000046 by lag 59,999. The [growth analysis](addendum_D/analytic_review.md) tests the next family of proposed corrections. The intervening clock study C remains a separate working note.

### First overcount in the product over atoms

[Two-page paper](euler/SRG_First_Euler_Overcount.pdf) · [Why 32 + 1 singles out eight](euler/successor.pdf) · [Interactive comparison](euler/explore.html) · [Proof and checks](euler/README.md) · [Lean coverage](../../lean/SRG_EULER.md)

The first shared height is the first Euler overcount after taking the square root exactly when the shortest permitted side is composite. At the first overcount the radius gap is always half the squared step. Eight alone makes the height one greater than that gap. The pair 3 and 11 wins at both steps 16 and 32.

### Four starts, three starts and the next step

[When the inner marks meet](euler/transitions/README.md) · [Compare neighbouring steps](euler/transitions/compare.html) · [Search results](euler/transitions/summary.md) · [Lean proofs](../../lean/SRG_TRANSITIONS.md)

At every square minus two the inner marks are one step away from the axis. At the next step they coincide. The comparison of 322 with all later steps gives seven smaller positive horizontal separations and 51 smaller positive vertical shortfalls. The marks reopen at 441 with separation 63².

## Earlier papers

1. [Three starting points, one observable height](height/three_starts.pdf) · 15 pages · [Source](height/three_starts.tex) and [addendum](height/addendum.tex). Pages 9–15 ask how to measure the zeros, test the two circles and octagon, and give a return path where the division of a fixed product really is hidden. A quadratic term of any positive strength breaks the agreement on the fourth reading of a single pulse.
2. [Three constants and the arithmetic of 33](constants/constants.pdf) · 9 pages · [Source](constants/constants.tex). The companion separates historical claims about the constants, factorization in a fixed monoid, the successor operation across levels and a proposed way to obtain cubic spectral weights.
3. [Three-Way mathematical corrigendum](three_way/three_way_corrigendum.pdf) · 3 pages · [Source](three_way/three_way_corrigendum.tex). Compare Figure 4 on page 13 of the [unchanged historical paper](three_way/three_way_final_draft.pdf) with the [deposit and reconstruction notes](three_way/README.md). The extra mark is consistent with a minimum. Its interpretation is tentative.

Hilmir Frímann Halldórsson proposes **12 + 12 + 8 + 1**. Two circles with twelve divisions each and an octagon contribute 32 labelled geometric roles. The last unit stands for the single reality experienced through them. This is a hypothesis. In the uniform angular model the eighth harmonic gives a test of orientation and calibrated mixtures. A time average can give the same reading. The extra unit also has a different meaning from the successor operation on integers.

[Lean proofs and coverage](../../lean/SRG_33.md) · [Release checksums](SHA256SUMS) · [Notebook](../START_HERE.md)

## Reproduce the calculations

Use Python 3.10 or newer with assertions enabled. The height checks use the standard library. The companion needs mpmath. From this directory in the author's Command Prompt environment, run

~~~cmd
conda activate torment
python -B height\verify.py height\check_output
python -B height\check_addendum.py
python -B constants\verify_arithmetic.py
~~~

For Paper III and A, use the same directory and environment. The calculation uses Python 3.11 and mpmath 1.3.0. Save the HTML file locally and open it in a browser to explore both stopping rules.

~~~cmd
python -B sharing\enumerate.py
python -B shells\independent\theta\check.py
python -B shells\registration\flags.py
python -B shells\independent\spectral\probe.py
python -B shells\prefix.py
python -B shells\certificate\certify.py
~~~

To render these papers, run `tectonic --untrusted paper_III.tex` inside sharing and `tectonic --untrusted addendum_A.tex` inside shells. The bundled vector graphics can be regenerated with sharing/figures.py and shells/registration/diagram.py using Windows Arial and ReportLab.

In the earlier papers' replay, the first and third commands write tables. The bundled vector plots allow a direct build with Tectonic and Times New Roman, Arial and Cambria Math. To redraw the plots, use the two scripts in the height directory with ReportLab and the plot script in the Three-Way directory with NumPy and Matplotlib.

~~~cmd
cd height
python -B figures.py
python -B draw.py
tectonic three_starts.tex
cd ..\constants
tectonic constants.tex
cd ..\three_way
python -B figures.py
tectonic three_way_corrigendum.tex
~~~

The checksums identify the distributed files. Regenerated PDF metadata, fonts and line endings may vary. This independent research supplement leaves the native kernel unchanged.
