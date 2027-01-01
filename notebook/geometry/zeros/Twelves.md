# Can three octagons give two twelves?

[Study index](README.md) · [Download the offline experiment](https://github.com/pzychozen/tri-octagon-toy-kernel/raw/refs/heads/main/notebook/geometry/zeros/Two_Twelves.html) · [Arithmetic proof](Span.md) · [Lean](../lean/modules/TwoDials.lean)

Hilmir Frímann Halldórsson asked why counting twelve divisions on each of two rims should make sense in the first place. In the observer construction the two sets of twelve already have different meanings. **One records equality of two squared sides. The other records a squared side halfway between the other two.** They alternate every 15°.

These are the three octagons of the [side comparisons](../exchange/README.md). The calculation concerns an observer's directions over a path. A physical body with three welded octagons would need its own connection to these directions.

## 1. The two tests separate exactly

Use a labelled triangle of positive size and distinct optimizing origins. The [three-zero derivation](ThreeZeros.md) defines its squared sides $A,B,C$, centroid $g$, two complex Fourier coefficients $a,b$ and optimal offsets $q$ with $q^2=-2ab$. Both coefficients are nonzero. Normalize the direction of $d=q/b$ to $v=d/|d|$. This removes the rotation common to all three vertices.

Write $X+iY=d^2$. By the [contrast identities](../lean/modules/Edges.lean), with $c=9|b|^2>0$,

$$
cX=2A-B-C,\qquad cY=\sqrt3(C-B).
$$

For the marked side A, either test says $X=0$ or $Y=0$. The union is $v^8=1$. For all three sides, keep the two types of test separate.

| What the observer detects | Equivalent cubic condition | Directions |
|---|---|---|
| Two equal sides | $Y(3X^2-Y^2)=0$ | $v^{12}=1$ |
| One squared side is the mean of the other two | $X(X^2-3Y^2)=0$ | $v^{12}=-1$ |

Indeed $c^2(3X^2-Y^2)=12(A-B)(A-C)$, and $c^2(X^2-3Y^2)=4(2B-A-C)(2C-A-B)$. The cubics are the imaginary and real parts of $d^6$. A nonzero sixth power on the real axis gives the first sign after squaring and normalizing. On the imaginary axis it gives the second. The two tests can agree only at the excluded merger.

Consequently the equality marks are at $30j$ degrees and the mean marks at $15+30j$ degrees for $0\le j<12$. Each letter contributes four marks of each kind. Each test class is invariant under permutation of the three sides. The two possible offsets give opposite bearings in the **same** class.

If a continuously tracked bearing changes to its negative, the intermediate value argument in [Compass](../lean/modules/Compass.lean) visits every line. Counting both ends of each visited diameter realizes the entire pair of grids. This counts distinct directions. For instance the synchronous staged 3B loop has 36 events and visits some directions repeatedly. A clock recording only the endpoints can miss them.

## 2. Putting the grids on two physical circles is a separate choice

Choose the two distinct optimizing origins as centres $p_+,p_-$ and set the common radius equal to their separation $L$. Each rim passes through the other centre. Choose a shared frame $r$ with $|r|=L$ and put the two sets at

$$
p_+ + r v,\quad v^{12}=1,\qquad
p_- + r w,\quad w^{12}=-1.
$$

**All 24 locations are distinct in every common orientation.** A coincident dot would give $|v-w|=1$. Then $z=v/w$ satisfies $|z|=|z-1|=1$, so $z+\bar z=1$ and $z\bar z=1$. It follows that $z^2-z+1=0$ and $z^3=-1$. This forces $z^{12}=1$, contradicting the two different twelfth powers. [Rims.lean](../lean/modules/Rims.lean) checks this argument.

In [Paper II, section 10](../../SRG_33/height/addendum.tex), aligning both grids with the line of centres left 22 locations. The observer comparison supplies the precise 15° relative offset that removes both coincidences. Try **Two rims → Align both** and then restore **15° offset**.

The placement is a construction. The tests select the two types on one direction circle. They do not assign a particular type to one of two spatial centres. Exchanging the origins keeps $v^{12}$ unchanged, so an identification of type with moving centre would fail to respect that exchange. At the merger $L=0$ this model of separate rims degenerates. Nor does the count yield eight extra independent directions by adding one of the three octagons a second time.

## 3. Where the nine belongs

For the nonunit arithmetic at step eight the admissible lengths are $9,17,25,33,\ldots$. The lowest height is $9=\sqrt{9\cdot9}$. At $33=\sqrt{9\cdot121}=\sqrt{33\cdot33}$ two different radii first agree. Thus

$$
33 = \underbrace{9}_{\text{lowest height}}+\underbrace{24}_{\text{height span}}.
$$

The **rank** is also 24. The [new all-step theorem](Span.md) proves that the equality of rank and span singles out eight among all integer steps greater than one, in this unit. These 24 heights have 23 gaps. The first gap is $\sqrt{153}-9$, the last $33-\sqrt{1025}$. They are unequal.

The preceding permitted summit is 25. [Paper III](../../SRG_33/sharing/rank.tex) counted twelve levels through 25 and twelve above it through 33. The lower band spans 16 units, while the remaining interval spans eight. The two bands contain five and two integer heights respectively. Their equality of size has a precise limit.

* **Follow rank.** Put level 1 at angle zero and advance 15° per level. Ranks 1 and 13 are opposite. Each band uses six marks from each test family.
* **Follow the band.** Put levels 1 through 12 on the equality grid in order, and 13 through 24 on the mean grid in order. Now the first three positions around the compass carry ranks 1, 13 and 2.

No map can do both. Neighboring marks have opposite twelfth powers, so even the first two levels of the lower band cannot both stay on one grid if their marks are neighbors. Reversing the direction or changing the zero angle cannot fix that conflict. [HeightSpan.lean](../lean/modules/HeightSpan.lean) proves the local obstruction and the exact count comparisons. The lab lets the reader choose either convention.

The geometry determines two regular sets of twelve. The arithmetic determines two ordered bands of twelve. A rule turning an individual height into a bearing remains open.
