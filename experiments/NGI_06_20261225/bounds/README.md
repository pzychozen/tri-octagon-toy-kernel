# NGI 06 · How much distortion does a selective reversal require?

**For the original 1,024 requests, an aspect cap of 9 permits 484 edits.** The supplied midpoint rule gets 448 under that cap. Intersecting the sign interval with the aspect interval before choosing the ratio recovers the other 36, using the same 60° image angle. At cap 3 a second possible image angle lets six more edits through. Another 28 sign-feasible requests require aspect above 9. The remaining 512 fail the unguarded sign test at every aspect.

A separate test rules out keeping all four analog gains at their requested values on this bank, even allowing 0.00001 absolute error on each gain. That result covers any one nonsingular real planar input map followed by the normalized cosine reader. Other readers and other histories remain open.

These are offline limits for [the approved experiment](../NGI_06.md). The calculations use information reserved for the evaluator. A receiver with withdrawn cues still has to identify a suitable map from whatever information it retained.

## Attainable counts

Each row starts from the same 512 successful, **unguarded** four-lesson histories in NGI 05 and separately revises X or Y. One primary gain must reverse while the other stays fixed. Each later cue must retain its sign. An optional guard keeps the specified signs strictly correct under **every input angle error through ±5°**, equivalently rotating the original-coordinate separating normal by that amount. Gain targets apply at the nominal directions. A 5° turn of a face after stretching would be a different perturbation.

| Guarded signs | 60° only, cap 3 | 60° only, cap 9 | Either angle, cap 3 | Either angle, cap 9 | No cap, either rule |
|---|---:|---:|---:|---:|---:|
| None | 336 | 484 | 342 | 484 | 512 |
| X′ and Y′ | 288 | 440 | 310 | 444 | 480 |
| X′, Y′ and the retained primary | 288 | 440 | 310 | 444 | 480 |
| All four | 250 | 438 | 302 | 438 | 456 |

The repeated counts for two versus three protected inputs are specific to this bank. The intervals can differ. If the shape controller also limits the bisector stretch to $1\le q\le4$, the two-angle counts at caps 3 and 9 become 338 and 484 without a guard, 302 and 442 for either middle row, and 278 and 438 for all four. Using both angles requires a modified phase choice. Merely widening the original bisection does not implement it.

## Two examples

* **Group 0, mask 7, edit X.** The allowed ratio satisfies $0<r<0.2881211$ approximately. Halving the upper endpoint gives aspect 10.0143. Accounting for the cap first gives $r=0.21607248$ and aspect 6.98231. In X, Y, X′, Y′ order the measured normalized gains go from $(-0.5,-0.5,-0.96004,0.72239)$ to $(0.5,-0.5,-0.38990,0.08222)$. The last two signs survive a large change in strength.
* **Group 6, mask 1, edit Y.** The 60° branch requires aspect strictly above 3.10915. Another image cosine $d=0.29289668$ with $r=1.60034513$ reaches aspect 2.66592. X stays near $-0.993603$ and Y moves from $0.399001$ to $-0.399001$. X′ and Y′ stay positive.

## Derivation

Let $X,Y$ be unit vectors with $c=X\cdot Y=-1/2$. Let $a,b$ be their signed target gains after the edit. In a frame aligned with the unit readout direction, their unit images are
$$
p=(a,\pm\sqrt{1-a^2}),\qquad q_v=(b,\pm\sqrt{1-b^2}).
$$
The possible dot products are $d=ab\pm\sqrt{(1-a^2)(1-b^2)}$. Exclude $|d|=1$ since the images would be parallel. Either sign of the output frame's transverse axis is available, so choose the orientation of $[p\ q_v]$ to agree with $[X\ Y]$. For a reversal of one old gain on the original pair, one root is $-c=1/2$. The other is $2ab-1/2$. Among the 512 feasible unguarded edits this second image collapses in 100 cases. The stretch in the handoff's parametrization is $q=\sqrt{3(1+d)/(1-d)}$.

All admissible maps for this choice have the form
$$
T=\lambda [r p\ \ q_v][X\ Y]^{-1},\qquad r=\|TX\|/\|TY\|>0.
$$
A common positive factor cancels from every gain and can set the determinant to one. An output rotation can be absorbed into a turn of the reader. For each cue $w=xX+yY$ and requested sign $h$ impose $h(xra+yb)>0$. For a guard impose this condition at both rotated endpoints. The intervening rays are positive combinations of those endpoints. Their intersection is an **open** ratio interval $I$, independent of the image angle.

If $\kappa=\sigma_{\max}(T)/\sigma_{\min}(T)$, expansion of the two columns gives
$$
K=\kappa+\kappa^{-1}
=\frac{\|T\|_F^2}{|\det T|}
=\frac{r+1/r-2cd}{\sqrt{1-c^2}\sqrt{1-d^2}},
\qquad \kappa=\tfrac12(K+\sqrt{K^2-4}).
$$
For either angle, clip 1 to the closure of $I$ and evaluate there. Take the lower value across valid angles. It is a minimum exactly when $1\in I$. Otherwise it is an infimum approached only by driving a protected response to zero. Of the 512 unguarded feasible requests, 336 attain a minimum and 176 have only an infimum. The worst infimum across both branches is approximately 2,085.86, compared with 4,171.71 for the largest chosen replay map.

For cap $B\ge1$ define $z=(B+1/B)\sqrt{1-c^2}\sqrt{1-d^2}+2cd$. If $z<2$ the branch fails. Otherwise intersect $I$ with the **closed** interval $[1/m,m]$ where $m=(z+\sqrt{z^2-4})/2$. At $z=2$ the sole candidate is $r=1$. This includes the 60° branch at cap 3. An endpoint excluded by the sign test cannot pass by equality.

## Why the analog test is stronger

Write $V_i$ for each original direction and $W_i$ for its unit image. In the readout frame each target specifies the first coordinate of $W_i$. Check the two possible signs of each second coordinate. Write $D_{ij}=\det(V_i,V_j)$, $d_{ij}=\det(W_i,W_j)$. Every invertible map must satisfy
$$
d_{ij}=\frac{\det T}{\|TV_i\|\|TV_j\|}D_{ij},
\qquad
D_{02}D_{13}d_{03}d_{12}=D_{03}D_{12}d_{02}d_{13}.
$$
The second equality cancels all image lengths and the common determinant. Reflecting all outputs about the readout axis preserves their first coordinates, so it suffices to test positive determinant. Each nonzero oriented pair must then preserve its sign.

[The integer interval check](cross-ratio.mjs) lets every target vary independently. At both ±$10^{-9}$ and ±$10^{-5}$, orientation excludes 15,104 of the 16,384 sign choices. The equality excludes the remaining 1,280. No request survives, including all 512 with feasible requested signs. As controls, preserving all gains or reversing all gains leaves an unexcluded candidate in all 512 histories apiece. Passing this necessary test alone would not prove existence.

## Reproduction and scope

From this directory use Node 24.24.0 with the existing NGI 05 and toy checkout in their original sibling locations. Each command replaces only the corresponding local evaluation outputs.

~~~text
node frontier.mjs
node measurement-check.mjs
node cap-check.mjs
node cross-ratio.mjs
~~~

1. [Frontier](frontier.mjs) computes the midpoint of the feasible semicircle intersection and compares it with the archived widths and weakest gains. It checks a second angular feasibility test, the explicit maps and their singular values. [Rows](frontier.csv) include excluded masks, open bounds, infima, attainment, cap decisions and feasible witness parameters. Blank entries have no corresponding candidate. [Summary](summary.json) includes input digests. The exact formulas above use ideal unit axes and an exact primary reversal.
2. [Measurement check](measurement-check.mjs) rebuilds the 512 histories with the original receiver and three powers. [Measured values](measured.csv) differ from midpoint predictions by at most $5.78\times10^{-15}$. It lets each pair run 4,096 more free updates and tests equivalent rotated input maps at readout. The largest primary error was $1.35\times10^{-13}$ or less. [Examples and residuals](measurement.json) concern an offline rotated readout. Actual face writes and their timing belong to the separate learner experiment.
3. [Cap check](cap-check.mjs) tests the **either-angle** ceilings independently using measured targets with absolute tolerance $10^{-9}$. It encloses the widest necessary sign interval and tests the easiest possible aspect quadratic in that interval. For general input columns its nonpositive condition is $B\|Y\|^2 r^2-Mr+B\|X\|^2\le0$, with $M=(B^2+1)|\det(X,Y)\det(p,q_v)|+2B(X\cdot Y)(p\cdot q_v)$. It also verifies explicit binary-rational witnesses for every positive result. For the supplementary singleton at cap 3, the tolerance witness shifts the image cosine inward by $10^{-10}$. The ideal calculation retains the exact equality. [Counts](cap-check.json) match in all 12 cells.
4. [Cross-ratio results](cross-ratio.json) and [individual eliminations](cross-ratio.csv) use the same [integer arithmetic](intervals.mjs). Inputs are the recorded binary64 numbers, scaled exactly by $2^{128}$ and padded by $10^{-14}$ per input coordinate. Outer target boxes round outward and sufficient witness tests round inward. Square roots use integer brackets. Using $3.141592653589<\pi<3.141592653590$, alternating Taylor bounds verify the guard sine and cosine boxes centered at $0.087155742748$ and $0.996194698092$ with radius $10^{-11}$ at $\pi/36$. This is a reproducible finite-data check. It gives no universal guarantee for arbitrary future cue families.
