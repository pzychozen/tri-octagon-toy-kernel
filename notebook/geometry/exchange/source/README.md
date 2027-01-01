# Where 45° appears
## A supplement to *When the observer changes sides*

Hilmir’s question was how the 45° direction could arise from the geometry. The answer here concerns the **relative direction of a continuously tracked maximizing origin**, measured in the Fourier coordinates of the observer-exchange study.

Open the companion HTML. It starts at the first diagonal of 3B. Try Next 90°, then Next 45°. Compare with Straight chords. The buttons visit successive events of the selected type and wrap around. A diagonal means an acute angle of 45° from the initial **line**, including bearings such as −45° and −135°. These angles concern a path in a plane. No spatial hinge angle is inferred.

## The construction

Use the notation of the preceding study, where p is one maximizing origin, g is the centroid, and a and b are the two nonzero Fourier modes. Put

$$
 d=(p-g)/b,\quad S=(a/b)/(a_0/b_0)=(d/d_0)^2,\qquad
 u=\frac{d/d_0}{|d/d_0|}=x+iy.
$$

A continuous exchange takes u from 1 to −1. Each of the three real functions x−y, x, x+y changes sign. By the intermediate value theorem each has a zero strictly between the endpoints. These three events must occur at distinct times because no two of the three lines meet on the unit circle. No monotonicity, equally spaced times or angular speed is assumed.

The first and third equations compare the squared projections on the starting and perpendicular axes. Equality means x² = y² = 1/2. Equivalently u is perpendicular to its reflection across the initial line because their dot product is x²−y². Using the opposite bearing at each time as well, we obtain the four diameters with directions

$$
 \{\pm1,\ \pm i,\ \pm(1+i)/\sqrt2,\ \pm(1-i)/\sqrt2\}.
$$

They mark a regular octagon of **unit directions across different moments**. Exchange forces every line orientation. The additional selection principle is the Euclidean symmetry of the first two axes, retaining the axes themselves and the directions that give them equal squared weight. This explains the eight marks without claiming that the evolution has eight states or uniquely selects the number eight.

The reflected bearing in this dot product uses a fixed axis of the relative direction plane. Mirroring the entire labelled physical triangle also transforms its Fourier basis. Those operations should be distinguished.

## The six paths

| Orbit | Path | Diagonal events | Perpendicular events | Signed diagonal count |
|---|---|---:|---:|---:|
| 3A | host-aligned chords | 4 | 1 | −2 |
| 3A | amplitude and kick | 10 | 1 | −2 |
| 3B | host-aligned chords | 0 | 0 | 0 |
| 3B | amplitude and kick | 6 | 3 | −6 |
| 4 | host-aligned chords | 4 | 1 | −2 |
| 4 | amplitude and kick | 10 | 1 | −2 |

The six paths reuse three relative returns. Along each piece we isolate zeros of the real part of Y = a conjugate(b) conjugate(a₀) b₀. Since Y = |b a₀|² S, these are precisely the diagonal events. At a simple crossing the signed contribution is −sign(Im Y) sign(Re Y′). Each of the two imaginary rays counts the winding of S, hence the combined signed count is twice the winding. Backtracking adds events without changing the net. The original opposite-ray test counts perpendicular events separately. Both tests used the same orbit enclosures.

For the first amplitude leg of 3B, the local fractions are approximately 0.41428525, 0.48394052 and 0.50941820 respectively for the first diagonal, perpendicular and second diagonal. They are not fractions of physical time. The returns are unstable, outside the ordinary diamond start region. The calculation makes no claim about the selected limiting two-cycle.

## Evidence and replay

- Diagonal.lean checks two results over an ordered commutative ring. Each projection is assumed to have the intermediate-value property needed here. For a continuous real path that hypothesis follows from the usual intermediate value theorem. The file proves the abstract implication, including distinct interior times. It does not formalize the analytic lift or numerical events.
- The supplied observer review contributes the original files cross/quarter.py, cross/verify_cross.py, native/seeds.json and two numerical premises. The new cross/diagonal.py reuses that verifier, re-isolates the cycles, subdivides entire path pieces using Arb and requires a derivative sign and opposite endpoint signs for each reported root. A second tally rotates the supplied half-ray test by ±i. These checks share code and the same interval library.
- diagonals.csv lists all 34 isolated crossings. Each bracket is [m,m+1]/2^n on the named local piece, with n = 34. motion.json feeds the viewer, which uses rounded coordinates for display. The seven perpendicular brackets have n = 26.

From the extracted folder with Python 3, python-flint 0.9.0 and Lean 4.37.0-rc2 available, run the following commands. The last step builds the companion viewer from the regenerated tables.

~~~sh
python -B cross/quarter.py
python -B cross/diagonal.py
lean -DautoImplicit=false -DwarningAsError=true Diagonal.lean
python -B build.py
~~~
