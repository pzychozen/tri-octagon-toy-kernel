# Two families and the order of a journey

**Hilmir Frímann Halldórsson · Tri-Octagon geometry · 1 January 2027**

[Download Lab 08](https://github.com/pzychozen/tri-octagon-toy-kernel/raw/refs/heads/main/notebook/geometry/families/Two_Families.html) · [All eight labs](https://github.com/pzychozen/tri-octagon-toy-kernel/raw/refs/heads/main/notebook/Geometry_Labs.zip) · [Minimum states](States.md) · [Counting the journeys](Counting.md) · [Geometry index](../README.md)

Two observer journeys can end at the same point after the same number of crossings. One can retrace every step while the other makes a full turn. How much of the journey can an observer recover from just the kind of boundary crossed?

Write **E** for a crossing where two sides are equal and **M** for one where a squared side equals the mean of the other two squared sides. Erase the side names, crossing directions, coordinates and times. Retain the order.

**Cancel neighboring EE or MM pairs until none remain. The number of letters left is exactly $12|w|$, where $w$ is the winding of the side contrast.** A whole winding of the contrast gives half a turn of a continuously followed observer direction.

## Three paths with the same counts

Start Lab 08 with **Constructed paths**. Each path crosses all six lines four times each. Use $F=(ME)^3$ and $H=(EM)^3$. In the chosen orientation each F advances six sectors and each H retreats six.

| Path | Blocks | Letters left | Absolute contrast turns | Final observer |
|---|---|---:|---:|---|
| I | FFHH | 0 | 0 | Returns |
| II | FFFH | 12 | 1 | Exchanges |
| III | FFFF | 24 | 2 | Returns after a full turn |

Now select **3B schedules**. Change 3.6608% to 3.6609%. Both produce 40 events. The surviving lengths change from 36 to 24. The exact five-state rule for at most two turns reports two in **both** cases. The first lies outside its domain. The bit tracking exchange still works.

![The five-state ambiguity on a three-turn 3B path](three.png)

The first three paths are abstract sector walks. The five additional words use the [published interval-isolated crossing order](../zeros/Order.md) of one prescribed interpolation of the 3B orbit. Equal spacing on the screen represents successive events. The underlying time intervals vary.

## Why the cancellation rule works

Use the labelled squared sides $A,B,C$ from [Where the three zeros meet](../zeros/ThreeZeros.md). Write

$$
Z=B+C-2A+i\sqrt{3}(B-C).
$$

Consider a closed contrast path avoiding $Z=0$, starting off every test line, with finitely many isolated transverse crossings. This includes relative returns after removing a common rotation. A touch without a sign change is omitted. An actual merger breaks the labelling rule.

The six lines cut the contrast plane into twelve sectors. Every boundary has an E or M label, alternating at 30° intervals. The normalized observer bearing $v$ satisfies $v^2=-Z/|Z|$. Consequently the lifted marks are separated by 15°. This is the [pair of twelve-point grids](../zeros/Twelves.md).

Lift the sectors to consecutive integers. Entering a sector through an E boundary leaves exactly one E boundary to exit through, the one just crossed. Thus EE retraces one step. The same applies to MM. Each deletion preserves the endpoint of the lifted walk. A word with no deletable pair alternates, so it moves entirely in one direction. Its length is the absolute difference of the lifted sectors, which for a closed path is $12|w|$. The first remaining letter determines the direction once the initial sector parity is known.

[CancelTurns.lean](../lean/modules/CancelTurns.lean) proves existence and uniqueness of the fully reduced word, invariance under each deletion and the length formula for arbitrary starting sectors. The continuous path assumptions enter through the sector construction above.

### A direct calculation without a stack

Give M the value $+1$ and E the value $-1$. Alternate the signs of these values by position, starting with a plus. The sum is the signed displacement up to initial orientation. Every step flips sector parity, which is precisely why the signs alternate. Closed words have even length, so

$$
|w|=\frac{|\#M_{\rm odd}-\#M_{\rm even}|}{6}.
$$

Positions start at 1. A reflected starting sector negates the signed answer while leaving its magnitude unchanged. This calculation can even be made after erasing order within each set of odd or even positions. An external position counter supplies extra information if used in a state-minimum experiment.

## Are E and M special?

Yes, in a specific sense. Color each of the six unoriented lines with either of two letters. Let $c_0,\ldots,c_5$ be the values $+1$ or $-1$ in angular order and put

$$
J=c_0-c_1+c_2-c_3+c_4-c_5.
$$

There are $2^6$ ways of assigning the colors. For **any** such assignment the fully reduced length is $2|J||w|$.

To prove it, attach increment $(-1)^j c_{j\bmod6}$ to the step from sector $j$ to $j+1$. Reverse steps carry its negative. These increments give the positional sum above up to an initial sign, even when the colors cease to alternate. The sum telescopes along the lifted walk, and every twelve forward steps contribute $2J$. For any binary word the absolute positional sum equals its reduced length, since deleting two equal letters preserves the sum and all remaining contributions have one sign.

| Surviving letters per turn | Number of colorings | Consequence |
|---:|---:|---|
| 0 | 20 | Some closed paths with different magnitudes have identical words |
| 4 | 30 | Magnitude recoverable after rescaling |
| 8 | 12 | Magnitude recoverable after rescaling |
| **12** | **2** | All twelve steps survive a monotone turn |

Only the original E/M partition and its global swap attain the maximum. For zero gain a cyclic shift of the six colors is a palindrome. Start at that cut and call the forward half-turn word $P$. A full turn gives $PP$, while a half-turn out and back gives $P$ followed by its reversal, the identical word. The same counterexample can be reached from any prescribed sector by adjoining a common approach and its reverse. [ColorTurns.lean](../lean/modules/ColorTurns.lean) proves the displacement law, the maximality criterion and the finite palindrome test. [verify.py](verify.py) enumerates the coloring counts.

## A test for the 24 heights

Follow **one** continuous observer bearing. Suppose a closed contrast path has exactly 24 crossings. The 24 successive marks are all distinct **if and only if** $|w|=2$. An immediate reversal repeats a mark. Avoiding every reversal forces 24 consecutive steps in one direction, visiting every lifted boundary exactly once. Conversely displacement of magnitude 24 allows no reversal. [MarkedTour.cover](../lean/modules/MarkedTour.lean) formalizes the statement with the marks counted modulo 24.

Among the 11,662 walks with four crossings of each line, only the two fully alternating words visit every mark once. Thus a proposed assignment of the [24 arithmetic levels](../zeros/Span.md) to successive distinct marks would force a double turn. It would alternate E and M, so the lower twelve levels could not all go to one family. The necessary condition leaves the starting direction, orientation and physical assignment open. The arithmetic alone has yet to select a journey.

## Verification and provenance

The [original packet](source/README.md) includes the supplied [viewer](source/Two_Families.html), [17 statements](source/TwoFamilies.lean), [verification code](source/check.py), numerical transcript and hashes. This edition preserves those files unchanged. The [combined Lean suite](../lean/README.md) counts the supplied module once. It adds the full cancellation proof, the color and tour theorems, a [sharp state bound for every winding limit](States.md) and a separate lower bound at fixed length.

Run the [main numerical replay](../replay.py) and [Lean audit](../lean/verify.py) as in the [geometry setup](../README.md). For just the checks here, run the following from this directory with Python 3.11. The last two commands need Pillow and Firefox. Use the browser option `--browser PATH` for a different installation.

~~~bat
conda activate torment
python -B source/check.py ../zeros
python -B verify.py
python -B ui/check.py
python -B ui/check.py --input source/Two_Families.html
~~~

The checks cover counts, the five schedules and both viewer layouts. The continuous winding argument, the enumeration formula and the interpretation of geometric marks are separate from the discrete Lean proofs.
