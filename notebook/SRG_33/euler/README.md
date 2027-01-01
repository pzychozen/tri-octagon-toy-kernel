# When does the Euler product overcount?

[Original two-page paper](SRG_First_Euler_Overcount.pdf) · [Why 32 + 1 singles out eight](successor.pdf) · [Independent proof](FIRST_OVERCOUNT.md) · [Offline explorer](explore.html) · [Lean coverage](../../../lean/SRG_EULER.md) · [Series](../README.md)

At step four two radii first meet at height 15. Both splits regroup the atoms 5, 5, 9. At height 21 the splits give different atom lists. At step eight the first meeting at 33 already gives two lists. Download the explorer and open it locally to compare the diagrams at steps 3 through 1,000. Keep the other files beside it for the links.

The original PDF's closing Lean status records the submission date. **The later verification supersedes that line.** The two Lean modules now prove the general minimum, the count of two atomic factorizations up to permutation, the full first fibre, exactly two radii and the radius gap. They also prove the following two extensions for integer steps at least three.

* At the first overcount the height is the radius gap plus one if and only if the step is eight. This uses the given unit of length.
* The inverse pair 3 and 11 minimizes at precisely steps 16 and 32. Only at 32 is their product the immediate successor of the step.

The [independent argument](FIRST_OVERCOUNT.md) takes a common ordinary prime from two different atom lists. It also describes the signed Euler corrections. For three primes, these include the negative Catalan sequence. The formal series identities about later corrections have separate written proofs and integer checks.

## Consecutive steps

[When the inner marks meet](transitions/README.md) examines the four-to-three transition at 322 → 323 and the reopening at 441. [Compare three steps](transitions/compare.html), filter the gaps and enlarge the inner marks. The [proof map](../../../lean/SRG_TRANSITIONS.md) gives the exact scope of each result.

## Reproduce the integer checks

Use a copy of this folder, since check.py regenerates results.csv. The calculations use the Python standard library with assertions enabled.

~~~cmd
conda activate torment
python -B check.py 512
python -B count_1089.py
python -B verify_atoms.py
~~~

The first script supplies the predicted upper limit and directly enumerates every coefficient up to it. It includes one unit per modulus. The [recorded summary](validation.txt) gives 415 agreements and 95 differences in 510 steps, across 67,151,415 coefficients. The [full table](results.csv) was reproduced byte for byte. Each row gives step K, first side d, first shared and first overcount products G and E, agreement, their two coefficients, closest and minimizing pairs, all four sides at G and E, then the term count. The [small enumeration](count_1089.txt) lists the two atom multisets and three ordered starts explicitly.

The [independent checks](results.txt) test the predicted fibres through step 1,000, enumerate all coefficients through the first overcount for steps 3 through 16, then remove and restore Euler factors through 62,073 for step eight. For example 1,881 needs another correction after 1,089. The smallest negative exponent appears at 62,073. The signed exponent convention uses positive exponents for numerator factors.

## Editions

Hilmir Frímann Halldórsson proposed the geometric and counting questions. The original note and direct coefficient check were prepared with ChatGPT. The independent gcd argument, correction analysis, successor theorem, explorer and Lean work were developed with Codex. The inverse-residue argument and its first Lean proof were recorded before reading the two-page submission. The 1,089 example and the two-prime correction had been disclosed earlier. No priority claim is made. For earlier background on nonunique factorization see [C. O'Neill on the Hilbert monoid](https://cdoneill.sdsu.edu/slides/20141021-postdoc.pdf#page=21).

This directory retains the supplied standalone PDF and the original numerical materials. The PDF in the supplied ZIP has different bytes, identical extracted text and identical rendered pages in the comparison. The original README's outdated verification status is superseded above. For the companion [source](successor.tex) and [body](successor_body.tex), run **tectonic --untrusted successor.tex** with Times New Roman, Cambria Math, Consolas and Arial available. The [vector diagram](radii.pdf) is bundled. [plot.py](plot.py) regenerates it with ReportLab and Windows Arial.
