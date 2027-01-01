# Three starts, one observable height

On a circle with a split diameter, the height above the split is the square root of the product of the lengths on either side. Both lengths must exceed one and leave remainder one upon division by eight. The first height with exactly three ordered representations is **33**.

| Left | Right | Height | Squared height after adding 8 on both sides |
|---:|---:|---:|---:|
| 9 | 121 | 33 | 2193 |
| 33 | 33 | 33 | 1681 |
| 121 | 9 | 33 | 2193 |

Even an experiment that treats both sides alike can tell the middle start apart. What would keep the three starts indistinguishable forever?

## Papers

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

The first and third commands write tables. The bundled vector plots allow a direct build with Tectonic and Times New Roman, Arial and Cambria Math. To redraw the plots, use the two scripts in the height directory with ReportLab and the plot script in the Three-Way directory with NumPy and Matplotlib.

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
