# Addendum D · Moving weights and arithmetic correlations

[Eight-page paper](addendum_D.pdf) · [Offline GPU comparison](scale.html) · [Proof map](../../../lean/SRG_IIID.md) · [Earlier papers](../README.md)

**Edition 1.0, 1 January 2027.** Hilmir Frímann Halldórsson posed the geometric and observer questions. The original seven-page study and first 24 Lean theorems were developed with ChatGPT. This edition incorporates an independent Codex review, a trained-reader replay on a second platform and new mathematical results. The study of infinite positive representations uses the same [arithmetic target](../mirror/observer/PHASE_MEASURE.md) as Addendum B. The trained-reader experiments are separate.

## What changed in review

* The 24 standalone proofs passed on the pinned Lean version. They have been integrated with 43 further results. Six modules check the finite arguments. The proofs of growth, the individual reader certificates and the interval calculations have separate dependencies.
* Two experimental readers were tested on eight histories. All 400,896 coordinate tests passed again. The reported limit of 5.3255% uses the tighter bound on the fifth difference, since the rounded initial inequality alone gives a weaker conclusion. Under the frozen-observer comparison the stronger speed bound is 0.00002168 per tick in operator norm.
* [Six readings suffice](PREFIXES.md) on the second replay if synchronous similarities are preserved. The first impossible prefix lengths are 5, 5, 4 and 6. This uses exact inequalities for the saved finite traces. The two platforms gave different binary traces and the shorter prefix claims concern the second run.
* At the fitted anchor the first error is controlled by the enlarged Schur pivot. At size 65 the normalized deficit is about $5.79503\cdot10^{-422}$ at lag 130. At the other anchor the size-64 construction passes all 65 early intervals but its raw mass already differs. The [independent integers](independent.json), [direct comparison](interval.log), [full errors](errors.json) and [matrix run](replay.log) were reproduced, including all 133 coefficients. Model 0 uses the centre, model 1 the fitted anchor. Intervals around zero on the exact prefix are computational widths.
* The [growth calculation](analytic_review.md) gives the excess $\tfrac12\log\log x+\tfrac12+o(1)$ for D. It excludes any fixed finite list of the specified smooth corrections with canonical weights and a finite head. An [independent first-frequency test](atom_test.txt) also excludes five specific tails even if arbitrary additional positive channels are allowed.
* The [finite-window argument](FINITE_WINDOW.md) gives a quantitative limit. With the unchanged D tail and a positive semidefinite remainder, at least one raw model lag exceeds the target by more than 0.0000046 through lag 59,999. The arithmetic upper bound uses [Platt and Trudgian's finite verification](https://arxiv.org/abs/2004.09765) through height 10,000 only. An exact fitted positive model cannot continue to size 30,000 with this tail. The result gives an upper bound. The earliest failure of a residual positivity test remains undetermined.

All of these results concern specified representations. They settle neither the Riemann hypothesis nor generalized Ramanujan.

## Replay the public mathematics

Use Command Prompt in this directory and keep assertions enabled. The basic route uses standard Python. The second and third routes also need python-flint 0.9.0. The verification was performed in Python 3.11 on Windows. Exact textual comparisons of Arb displays can depend on the library build.

~~~cmd
conda activate torment
python -B replay.py --basic
python -B replay.py
python -B replay.py --full
~~~

The [driver](replay.py) checks the arithmetic witness, saved scan scores and the interval constants in the Lean source if present. The default also checks the 133 saved dyadic enclosures at 4,000 bits and evaluates all five first frequencies at 256 and 384 bits. The full run regenerates the directed integers and both matrix families in a temporary directory, then compares all entries with the archived output. Allow several minutes. The earlier [certificate method](CERTIFICATE.md) uses unchanged [code](certify.py) and the unchanged [65 inputs](enclosures.json). For 133 entries [independent.py](independent.py) sets P = 2688, K = 132, J = 2360, L = 840, T = 575 and GAMMA_N = 490. [infinite.py](infinite.py) uses 6,400-bit arithmetic by default. The original standalone proofs were checked in isolation. For the integrated formal audit follow the [Lean instructions](../../../lean/README.md).

## What the GPU did

The [OpenCL program](growth_scan.py) compares a block beginning at index 32,768 for D and the inverse of the smooth count $\Phi(t)=(t/(2\pi))(\log(t/(2\pi))-1)$. At each of 201 real arguments, a local RTX 4090 summed 16,777,216 terms per law in FP64, giving 6,744,440,832 evaluations. The small CPU comparison differed by at most $9.55\cdot10^{-15}$. The main GPU kernels took about 0.15 s excluding compilation, transfers and host processing. The [201-row table](gpu.csv) records the truncated values and heuristic score. No cloud worker was needed.

The first sampled crossing of D's partial sum over the arithmetic asymptotic was at 34,750. The largest search score on this grid occurred at 43,000. At 42,000 an independent rational lower bound using a larger block was sufficient. The numerical crossing is not an exact crossover theorem. The score in the graphic uses the finite kernel with unit-modulus frequencies. The rigorous upper bound allows off-line zeros above the published verification height.

The optional command **python -B growth_scan.py --gpu** writes a fresh gpu.csv in the current directory. Use a scratch copy for this. It needs NumPy, PyOpenCL and a local double-precision OpenCL device. Without the flag it runs a small CPU sample. The shipped HTML is a snapshot of the recorded CSV and runs offline. The scripts in the public replay contact no paid services.

## Reader reproduction boundary

The two tests concern different observer classes. Signed real weights retain the direction of each coordinate up to sign. An arbitrary shared isometry preserves synchronous similarities. Neither condition is automatic for a history-dependent measurement that also mixes directions and changes those similarities. The test windows and weights were chosen after inspection. The reported bounds are deterministic statements about those records.

The source run used Python 3.12.16, CPU PyTorch 2.12.0 and NumPy 2.3.5 on Linux. The second used Python 3.11.15, CPU PyTorch 2.12.0 and NumPy 2.4.4 on Windows with SciPy 1.17.1 for matrix proposals. Both checkpoint digests matched. The original 15-reading input hashes and replay hashes differed on all eight paths, so each certificate was recomputed. The aggregate seven-reading lower bounds and outcomes are given in the paper.

Raw inputs, prompts, trained weights and identifying details are excluded. The public mathematical scripts reproduce the target-side bounds. Independent regeneration of the observed quantities requires the separate authorized records. For an existing local collection of those records use eight compressed NumPy files named rawXYZ.npz where X is 1 or 2, Y the assignment bit and Z the drive bit. Each contains four complex64 arrays of 65 snapshots in current, previous, difference and memory order. Current and previous frames have axes 8 by 36 by 3. The difference and memory frames have shapes (8, 2, 54) and (8, 2, 54, 54). The last 18 entries along the middle axis pair with the first 18. The memory contributes 46,656 complex entries per snapshot.

In a scratch directory of these records set TRACE to the full path. Use a C++17 compiler supporting signed 128-bit integers, IEEE arithmetic and the indicated sanitizer. The sample Command Prompt sequence below assumes an available compatible compiler. The program reads only the supplied binary input. On Linux build the binary as certify without the .exe suffix.

~~~cmd
g++ -O2 -std=c++17 -fno-fast-math -ffp-contract=off -fsanitize=undefined -fno-sanitize-recover=all certify.cpp -o "%TRACE%\certify.exe"
python -B verify_lines.py
python -B shared.py
python -B six_readings.py enclosures.json --trace "%TRACE%"
python -B prefixes.py enclosures.json --trace "%TRACE%"
~~~

[Line verification](verify_lines.py) calls the [integer witness checker](certify.cpp). [Shared motion](shared.py) writes aggregate bounds inside TRACE. [Six readings](six_readings.py) also runs without traces for the arithmetic side. The [completion tests](prefixes.py) require local traces for both the feasibility and the exclusion witnesses.

## Typeset

Run **tectonic --untrusted addendum_D.tex** with Times New Roman, Cambria Math, Arial and Consolas available. [Source](addendum_D.tex), [first four pages](paper.tex), [remaining pages](results.tex) and the [vector plot](scale.pdf) are bundled. [plot.py](plot.py) regenerates the plot with ReportLab and Arial on Windows.
