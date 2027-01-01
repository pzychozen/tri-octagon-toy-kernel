# Reproducing the 3B results

[Article](README.md) · [Formal results](../lean/README.md) · [Geometry suite](../README.md)

From the repository root, use the commands in the [geometry guide](../README.md#reproduce-the-collection). The replay verifies the distributed hashes first and regenerates numerical outputs in a temporary folder. It leaves the checkout unchanged. Keep Python assertions enabled. Arithmetic runs on CPU.

## What each check establishes

1. [Seven real equations](native/certify.py) refine [three seed guesses](native/seeds.json), fix the phase of the first site and verify the root, nonzero prestages, strict period, unstable derivative and two reconstructions. The first conjugation convention is fixed in [the protocol](PROTOCOL.md). [Recorded values](native/validation.log).
2. [Five equations](source/cross/verify_cross.py) eliminate the unknown rotation and count crossings with independent derivatives. The same Arb library and mathematical premises are used. [Recorded values](arb/results.jsonl) · [Details](proof/Returns.md).
3. [Original diagonal computation](source/cross/diagonal.py) and [quarter-turn check](source/cross/quarter.py) subdivide whole segments, including the continuous kicks. The [original supplement](source/README.md) explains the relative reference line.
4. [Side-length check](native/ruler.py) starts from the seven-variable enclosures. With the squared sides denoted by $A,B,C$, form $Z=B+C-2A+i\sqrt3(B-C)$. Since $Z=18a\bar b$, relative diagonal events are zeros of $\Re(Z\bar Z_0)$. The separate side events compare the three squared distances directly. The code encloses the functions and derivatives over dyadic intervals. If zero is excluded the interval is finished. With a strict derivative sign the two endpoint signs decide existence and uniqueness. All unresolved intervals are subdivided. Every reported crossing has a nonzero companion coordinate. The replay compares each of the 34 relative brackets and both signs with [the original table](source/diagonals.csv).
5. [Side events](side_events.csv) list 194 events across six paths. Local parameter brackets are $[m,m+1]/2^n$ on the indicated piece. Tests eq0 and avg0 mean $B=C$ and $B+C=2A$. The other indices cycle the letters. The companion is the other test, in the order $B-C$ and $B+C-2A$. Its sign distinguishes the two possible lines for a given test. The twelve signed tests occur once each in every staged 3B tick. Tick numbers in CSV data start at zero.
6. [Site clocks](arb/clock_paths.py) evaluate nine spread bounds and six interpolation rules. [Phase boxes](native/kicks.py) test the full cube of kick progress independently at each update. The first two reported lower bounds are for the real parts of the first and second Fourier modes divided by their respective prestage values. The last integer counts the interval boxes. [Clock analysis](proof/Paths.md) · [Why continuations agree](proof/Compare.md).
7. [Mirror replay](diamond.py) starts from the labelled Cartesian vertices, checks the two reflected readings at all 302 positions for each launch, the closest cross-face gaps, 1,026 paired preparations, 54 arithmetic labels, a 0/3 witness and a 742/743 control. In [the visit table](diamond.csv), U and H_U are first entries in the two open windows. [The gap table](gaps.csv) is for display. The optional [additional screen](native/scan.py) used floating-point proposals. The slow case was subsequently enclosed.

## Source layers

The original four-tab [diamond](source/Vesica_Mirrors.html) and [diagonal viewer](source/Where_45_Appears.html) are preserved separately. The [expanded diamond](Diamond_Reviewed.html) adds relative returns. The [3B clock](The_3B_Clock.html) compares site clocks and draws the absolute side tests. Each works from disk. The display builders use rounded values, independently of the proofs of sign and closure.

The M2 and M3 JSON files under premises and source/premises are the respective input receipts. Their historical review descriptions belong to those computations. The 3B calculation only uses the indicated host, parameter and window bounds. [Paper G source](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex).

## Optional presentation checks

For the two new diagonal viewers, run from this directory with Firefox and Pillow installed on Windows. The checks launch temporary profiles, block network requests in probes and exercise both displays. The second test visits every listed side event and each label filter.

~~~bat
python -B ui\browser.py --no-screens
python -B ui\browser.py --input The_3B_Clock.html --name reviewed --shot ui\side.js
~~~

To regenerate the [five-page observer note](output/pdf/When_the_observer_changes_sides.pdf), run python -B paper.py on Windows with Matplotlib, ReportLab, pypdf, Georgia, Segoe UI and Consolas. The source drawings are vector paths. Different font versions may change the PDF bytes.
