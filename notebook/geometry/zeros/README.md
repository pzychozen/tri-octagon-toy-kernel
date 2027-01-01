# Where the three zeros meet

**Hilmir Frímann Halldórsson · Tri-Octagon geometry · 1 January 2027**

[Download both labs with the geometry collection](https://github.com/pzychozen/tri-octagon-toy-kernel/raw/refs/heads/main/notebook/Geometry_Labs.zip) · [Geometry index](../README.md) · [Next study · Two families](../families/README.md) · [Lean audit](../lean/checked.txt)

The three zeros are the components of the original graph operator evaluated on the three squared sides. Their sum is always zero. When all vanish on a triangle of positive size, the vertices form an equilateral triangle and **the two optimal observation points become one**.

| Start here | What to try |
|---|---|
| [Lab 06 · Three zeros and 3B](https://github.com/pzychozen/tri-octagon-toy-kernel/raw/refs/heads/main/notebook/geometry/zeros/Three_Zeros_3B.html) | Choose **B = C → All six**. Events 15–20 reverse. The positive ray gains a crossing. On a phone the panels stack in increasing spread order. |
| [Lab 07 · Two twelves](https://github.com/pzychozen/tri-octagon-toy-kernel/raw/refs/heads/main/notebook/geometry/zeros/Two_Twelves.html) | Isolate side A, restore all sides, then try **Two rims → Align both**. In **Heights** compare ranks 12 and 13 under the two assignments. |

Save the HTML files and open them offline. The first lab preserves the supplied viewer byte for byte. The second builds its arithmetic directly from the admissible lengths.

![The two possible assignments of heights shown in the second laboratory](twelves.png)

## The results and their limits

1. [The side-length identity](ThreeZeros.md) gives $L^4=(2/3)^5\|G\|^2$ in native triangle coordinates. The [formal extension](../lean/modules/Merger.lean) uses the kernel's own Laplacian on the three squared sides and proves the statement for distinct maximizing origins. A fully collapsed triangle has no origin attaining the target score.
2. [The complete clock range](Order.md) has two tangencies and one merger. A change from 3.6608% to 3.6609% reverses six crossings while all per-update counts stay fixed. Winding changes from $-3$ to $-2$. The merger occurs at about 3.66088723634%. The classification uses the specified staggered interpolation of the unstable 3B orbit. The discrete Paper G equations alone leave interpolation open.
3. [Two twelves](Twelves.md) separates the three marked octagons by what the observer compares. Their two regular twelve-point grids are offset by 15°. Placing them on two equal rims one radius apart gives 24 distinct locations. Choosing the centres and assigning the grids are extra geometric choices.
4. [Rank and span](Span.md) proves that $K=8$ is the unique step greater than one where the number of levels equals the span from the bottom to the first shared height. There is a closed integer count for every step. The growth order is $K\log K$. A separate analytic derivation explains how the leading coefficient varies.

## A sharp bound from the triangle

Write $S=A+B+C$, $\gamma=\det(z_1-z_0,z_2-z_0)$ and $Z=G_A+i(G_C-G_B)/\sqrt3$. The merger calculation also gives

$$
L^2=\tfrac49 |Z|,\qquad
S^2=(9L^2/4)^2+12\gamma^2.
$$

For fixed $S$, the largest separation occurs at collinearity. Precisely $L^2\le4S/9$, with equality exactly when $\gamma=0$. The other extreme is equilateral. In the positive-size case the centroid then gives the unique optimal origin. At a merger this is a statement about a common observation point, independent of any proposed physical meaning of zero.

## How much order is enough?

On a closed labelled shape path that avoids the common zero, choose any two of the six lines. Start off both lines, assume finitely many transverse crossings and record their labels in order. Ignore other events. Call the two labels X and Y. Then

$$
\text{exchange bit}=\#\{(i,j):i<j,\ w_i=X,\ w_j=Y\}\pmod 2.
$$

To see this, take the two independent linear tests as planar coordinates. This invertible change of coordinates preserves winding up to sign. At each Y crossing, the sign of the X coordinate selects one half of the Y line. The X sign toggles at each earlier X crossing. Its initial value makes an even contribution because the number of Y crossings is even. By the [ray argument](ThreeZeros.md), the remaining parity detects exchange. In particular the method does not require storing the times.

| Event | First bit | Second bit |
|---|---|---|
| Start | 0 | 0 |
| X | Toggle | Keep |
| Y | Keep | Toggle if first bit is 1 |

Read the second bit at the end. The lists XYXY and XXYY have identical histograms but yield opposite answers. For a deterministic machine reading just these two labels, with a fixed initial state and output determined by the final state, four states are necessary and sufficient. Three short words force the lower bound.

| Word | Required bit |
|---|---:|
| XYXY | 1 |
| XYXYXYXY | 0 |
| XYYXYXYX | 1 |

These words have even totals for each line. In the two-line plane they can be traced by crossing the requested boundary of the current quadrant each time and closing inside the starting quadrant. Let $T$ read XY, $R$ read YX and $s$ be the start. Since $T^2s\ne T^4s$, on at most three states $Ts,T^2s,T^3s$ must all be different and $T^3s=s$. Thus $T$ is a three-cycle. Its two letter maps must be permutations, making $R$ conjugate to $T$. But then $R^3Ts=Ts=T^4s$, contradicting the last two outputs. If a sensor already supplies the chosen half-line, a single parity bit suffices.

[CrossingWord.lean](../lean/modules/CrossingWord.lean) proves the discrete parity calculation and state bound. The passage from a continuous loop to the crossing list uses the argument above. The bound concerns this input model and all admissible words. Two particular 3B schedules alone would not establish the lower bound.

## Reproduce the work

From the repository root follow the [geometry setup](../README.md) and [Lean setup](../lean/README.md). On Windows start in Anaconda Prompt.

~~~bat
conda activate torment
python -B notebook/geometry/replay.py
python -B notebook/geometry/lean/verify.py --jobs 4
~~~

* The [supplied five-coordinate calculation](cross/trace.py) regenerates the original viewer and [progress table](progress.csv) and checks all 194 prior side events. The main replay runs in a temporary copy.
* The [independent seven-coordinate calculation](arb/order.py) starts from the earlier [native orbit enclosure](../exchange/native/certify.py). It verifies the five signed event words and isolates the three transitions. Both routes use Arb. The continuation and minimum-gap arguments are given in [Order.md](Order.md).
* [compare.py](compare.py) checks the 15 projections of each of the five event words and enumerates the products at 511 integer steps. The all-step theorems use proofs independent of that scan.
* With Firefox and Pillow installed, run [ui/check.py](ui/check.py) and [ui/dials.py](ui/dials.py) with Python. Use the option `--browser PATH` if Firefox is in a different location. Across desktop and phone widths, the first lab passed 650 assertions and the second passed 2,056.

[ThreeZeros.md](ThreeZeros.md) adapts the supplied algebra and numerical study. The combined edition adds independent checks, new proofs and a comparison of the two rank assignments. The [complete audit](../lean/checked.txt) includes the five supplied theorems once.
