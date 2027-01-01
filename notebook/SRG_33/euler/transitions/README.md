# When the inner marks meet

**SRG Paper III · Research note on consecutive steps**

Questions and geometric interpretation by Hilmir Frímann Halldórsson. Independent derivations, computations and Lean proofs by Codex.

[Compare the steps offline](compare.html) · [Lean proof map](../../../../lean/SRG_TRANSITIONS.md) · [Scan report](summary.md) · [First overcount](../README.md)

At step 322 two marks near the top of the smaller semicircle can look like a single point. Their actual horizontal separation is 644. At step 323 there is exactly one inner mark. Hilmir asked whether this change occurs before every square and which steps have gaps no larger than those at 322. He later singled out 441.

## A four-to-three transition at every square

**For each integer $n\ge3$, the first shared height has four ordered starts at $K=n^2-2$ and three at $K+1=n^2-1$. These are all the geometric transitions of that kind for $K\ge3$.** At $K+2=n^2$ the geometric count is four again.

The first Euler overcount also has four then three starts at the first two steps. The Euler rule admits extra transitions. For example, from step 5 to step 6 its count falls from four to three, while the geometric count stays four. At step 6 the two first squared heights are 637 and 3025, respectively. The counts refer to ordered starts at each event. Two unordered atom lists can give either three or four ordered starts.

| Steps | Closest pair before | Closest pair at the summit | First inner marks before | Height at summit |
|---|---|---|---|---:|
| 2 → 3 (geometry) | 1, 3 | 2, 2 | ±2 | 10 |
| 7 → 8 | 2, 4 | 3, 3 | ±7 | 33 |
| 322 → 323 | 17, 19 | 18, 18 | ±322 | 6,138 |
| 439 → 440 | 20, 22 | 21, 21 | ±439 | 9,681 |

**Proof.** Write $L_K(j)=1+Kj$ for a permitted length. At the first geometric event [Paper III](../../sharing/paper_III.pdf) chooses the factor pair $u\le v$ of $K+1$ minimizing $u+v$. Its two inner lengths are $L_K(1+u)$ and $L_K(1+v)$. The larger circle always has two reflected marks. The inner circle has two unless $u=v$.

At $K=n^2-2$, use $(n-1)(n+1)=n^2-1$. If two factors had sum at most $2n-1$, four times their product would be at most $(2n-1)^2<4(n^2-1)$. Thus $n-1,n+1$ are closest. At the next step the closest pair is $n,n$. Both products are composite, so the two stopping rules agree at both steps. Conversely the inner marks coincide at the first shared height precisely when the step plus one is a square. The number $n^2+1$ lies strictly between consecutive squares, giving the reopening.

The comparison is between progressions. Each change of $K$ changes the allowed lengths, the radii and the first height. The diagram makes no assumption about motion in physical time. Geometry also gives four then three for $n=2$. At step 2 the first shared product is $3\cdot15=5\cdot9=45$. There is no Euler overcount at step 2. An overcount would have a least one, but the inverse-residue formula would require an integer strictly between 1 and 2.

## A gap that grows while it looks smaller

Let $R$ be the smaller radius, $X$ the distance from either inner mark to the axis, $S=2X$ their separation and $h$ the height. Write $d=R-h$ for the vertical distance below the summit. At $K=n^2-2$,

$$
R=(n+1)K+1,\qquad X=K,\qquad h^2=R^2-K^2.
$$

The next summit has height $R+n+1$. At 322 the inner split is $5797\cdot6441$, so $R=6119$, $h=\sqrt{37338477}$ and $d\approx8.478173$. The fraction of the inner radius occupied by one offset is $X/R=1/(n+1+1/K)$. It tends to zero even though $X$ grows.

The absolute vertical gap also grows along this family. In fact,

$$
\frac{n-1}{2}-\frac1{2n}<d<\frac{n-1}{2}.
$$

For the lower inequality expand $[2nd-n(n-1)+1]R=n-1+nd^2>0$. For the upper one use $4[h^2-(R-(n-1)/2)^2]=3n^2+6n-13>0$. The intervals for successive $n$ are disjoint.

## Which later steps beat 322?

All entries in the last column are exhaustive for **either** stopping rule. The comparisons use positive distances. An exact summit gives zero and can be included separately in the explorer.

| Measurement | At 322 | Steps above 322 with value no larger |
|---|---:|---|
| Difference of radii | 51,842 | None |
| Horizontal distance to the axis | 322 | 341, 379, 419, 461, 505, 551, 599 |
| Distance between inner marks | 644 | The same seven steps |
| Vertical shortfall | ≈ 8.478173 | $K=t(t+1)-1$ for $18\le t\le68$, ending at 4691 |

The difference of radii is $K^2/2$ at either first event. If the threshold means 322 **units** for that difference, the range is $3\le K\le25$. If it means the radius difference at step 322, the range is $3\le K\le322$.

In either panel $S=K(v-u)$, where the Euler panel uses the minimizing inverse residues. If $K>322$ and $0<S\le644$, the positive integer $v-u$ must be one. Consecutive inverse residues force $K$ odd, so $K+1$ is composite and both rules agree. Consecutive factors are closest. Solving $322<t(t+1)-1\le644$ gives precisely $18\le t\le24$. The first step in that list, 341, has marks at ±170.5.

The vertical threshold admits 51 later steps. The [full vertical argument](vertical.md) includes the exclusions when $K+1$ is prime. All 51 improve strictly on the reference shortfall. In particular the marks at step 4691 are 4691 apart horizontally but only about 8.437134 below the summit.

## What reopens at 441?

At step 440 the inner start is $(9681,9681)$. At 441 the closest factors of 442 are 17 and 26. They have the smallest possible sum, 43, since $42^2<4\cdot442$. The two inner lengths are 7939 and 11908. Thus

$$
S=441(26-17)=3969=63^2,\qquad
\frac{2\Delta R}{S}=\frac{441^2}{3969}=49=7^2.
$$

We introduced this quotient after looking at 441. Its numerator is the difference of the diameters. Both lengths scale together. **Among square steps in the geometric panel, 441 is the first with positive separation and a square integer quotient greater than one.** Its first Euler event coincides. The criterion is not unique to this step. For example, step 1024 uses factors 25 and 41 and gives quotient $8^2$.

Here is an exact way to check minimality. Put $K=n^2$, $\ell=v-u$ and suppose the quotient is $b^2$ with $b\ge2$. Then $n^2=b^2\ell$ and $S=(b\ell)^2$ automatically. Below 441 one has $2\le b\le n\le20$. For every pair where $b^2$ divides $n^2$, Lean's kernel checks that $4(n^2+1)+\ell^2$ fails to be a square. Any actual factor pair would make this $(u+v)^2$.

There is also a uniqueness result with an explicit extra assumption. If the closest pair has the smallest sum allowed by the real bound, $u+v=2n+1$, then $\ell^2+3=4n$. Since $\ell$ divides $n^2$, it divides $9$. The choices $1,3,9$ give $n=1,3,21$. Only 21 has the required nontrivial square quotient. One family attaining this minimum sum is $n=m^2+m+1$ with factors $m^2+1$ and $(m+1)^2+1$. It gives 441 at $m=4$.

## Reproduce the work

Open **compare.html** locally. It computes steps 3 through 5,000 using the proved formulas. Switch rules, choose a distance and change the reference between 322 and 441. To include the exact coincidences choose **Include zero**. The lower view uses independent scales along the two axes so both inner marks are visible.

In a copy of this folder, run the following from Command Prompt. Both scripts use only the Python standard library.

~~~cmd
conda activate torment
python -B scan.py
python -B vertical.py
~~~

The [direct scan](scan.py) enumerates 2,522,441 unordered splits for steps 3 through 1,000. It reconstructs the first events from the splits and their atom lists. See [all distances](gaps.csv) and the [report](summary.md). The [vertical replay](vertical.py) checks the formulas independently through step 4691, cross-checks all direct rows, and writes the [positive hits](vertical.csv). The [Lean proof map](../../../../lean/SRG_TRANSITIONS.md) distinguishes the unbounded classifications from these finite computations.
