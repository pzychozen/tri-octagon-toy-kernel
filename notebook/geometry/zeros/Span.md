# When the number of heights equals the distance climbed

[Two twelves](Twelves.md) · [Study index](README.md) · [Integer replay](compare.py) · [Formal proofs](../lean/README.md)

**Theorem.** Take any integer step $K>1$. Use the progression $1+Km$ with $m=1,2,\ldots$, so each side of the split excludes the unit. Write $h$ for the least positive height attained at two distinct radii and $N$ for the number of distinct attainable heights up to and including $h$. In the original unit,

$$
\boxed{N=h-(K+1)\quad\Longleftrightarrow\quad K=8.}
$$

Every height is the geometric mean of its two side lengths. The lowest is therefore $K+1$. At step eight the bottom is 9, the first shared height 33 and the rank 24. Subtracting 24 from 33 returns the bottom. Rescaling the lengths would rescale the span while leaving the count unchanged.

[Paper III](../../SRG_33/sharing/rank.tex) proved that rank 24 singles out step eight. It also proved the span equality test within the family $K=t^2-1$. Here the comparison uses **every integer step greater than one**, without fixing the rank or requiring an integral first height. [HeightSpan.span_iff](../lean/modules/HeightSpan.lean) is the formal statement.

## The exact row count

Let $u\le v$ be the closest positive factor pair of $K+1$, including the pair with 1 when necessary. The [closest-factor theorem](../../../lean/TriOctagon/SRGClosest.lean) gives

$$
Q=h^2=(K+1)(K+u)(K+v).
$$

Order the progression indices $m\le n$ to remove reflection. In row $m$ the last possible column satisfies $(1+Km)(1+Kn)\le Q$. Put $a=1/K$, $x=h/K$, $s=\lfloor x-a\rfloor$. Then

$$
\boxed{N+1=\sum_{m=1}^{s}
\left(\left\lfloor\frac{x^2}{m+a}-a\right\rfloor-m+1\right).}
$$

Below the first shared height every sorted split is unique. Equal product and equal radius would fix both product and sum, hence the same two sides. At the top there are exactly two sorted splits, with indices $(1,1+u+v+K)$ and $(1+u,1+v)$. Remove the first and each height is represented once. This works when the second split is centred as well. See [ExactRank.one_duplicate and at_first](../lean/modules/ExactRank.lean) for the proof using integer division throughout.

At eight the rows have lengths 15, 6, 3 and 1. Subtracting the one duplicate gives 24. The [direct enumeration](compare.py) checks the floor count against distinct products for $2\le K\le512$.

## Why equality stops at eight

**Small steps.** For $2\le K<35$ equality would make $h$ an integer. Checking all ordered-by-size factorizations of $K+1$ leaves only the six steps below for which a square product is possible. For every excluded factorization the [finite certificate](../lean/modules/SmallSpan.lean) sandwiches its product strictly between consecutive squares. The smaller factor is at most five. The table uses the closest pair at each surviving step.

| Step | Bottom | First shared height | Span | Distinct levels |
|---:|---:|---:|---:|---:|
| 3 | 4 | 10 | 6 | 11 |
| 4 | 5 | 15 | 10 | 17 |
| **8** | **9** | **33** | **24** | **24** |
| 12 | 13 | 65 | 52 | 51 |
| 15 | 16 | 76 | 60 | 44 |
| 24 | 25 | 145 | 120 | 68 |

**Larger steps.** Suppose $K\ge35$. From the [shared-height bound](../../../lean/TriOctagon/SRGShared.lean) and the available witness $1\cdot(K+1)$,

$$
7K+1\le K+1+K\sqrt{K+1}\le h,\qquad
h^2\le (K+1)^2(2K+1)\le K^2(2K+6).
$$

Set $r=\lfloor h/K\rfloor\ge7$. Counting sorted splits with $m\le r$ and $mn\le 2K+6$ only enlarges the count when we allow every positive column. Bound each reciprocal after the fourth by $1/5$. This gives

$$
60N\le (2K+6)(12r+77),\qquad
60(h-K-1-N)\ge 38K-1026>0.
$$

For the second inequality use $h\ge rK$ and $(r-7)(K-2)\ge0$. This completes the exclusion. See [LargeSpan.margin](../lean/modules/LargeSpan.lean).

## How fast the count grows

The following bounds are [Lean checked](../lean/modules/LargeLower.lean) for $K\ge35$, writing $j=\lfloor\log_2 K\rfloor$.

$$
\frac{K}{8}\left\lfloor\frac{j-1}{2}\right\rfloor
\le N \le (j+1)(2K+6).
$$

The lower bound retains rows with $mn\le K$ and groups them by doubling the smaller index. The upper bound groups the enlarged reciprocal sum the same way. Hence the rank grows on the order of $K\log K$. The span grows on the order of $K^{3/2}$. The [formal limit](../lean/modules/LargeDecay.lean) gives $N/(h-K-1)\to0$ even as the closest factors vary.

For example, at $K=441$ the closest factors are 17 and 26. There are 1,550 levels and the count is about 16.7% of the span. The exceptional equality at eight does not recur at larger scales.

## A finer prediction from the factors

**Analytic derivation.** This section starts from the formal row count. The following error estimate and classification of limiting values are pencil-and-paper results, outside the Lean audit. Logarithms here are natural. Let $\gamma$ denote Euler's constant. For every $K\ge2$,

$$
-16<N-x^2(\log x+\gamma-\tfrac12)<x.
$$

To prove this, write $d=x-s$, $H_s=\sum_{m=1}^s 1/m$ and let $F$ be the sum of the fractional parts removed by the $s$ floors. Then $0\le F<s$. Subtracting the main term in the estimate from the row formula gives the exact remainder

$$
D=x^2(H_s-\log s-\gamma)+\phi+\tfrac{s}{2}-1-F-sa
-a x^2\sum_{m=1}^s\frac{1}{m(m+a)},\quad
\phi=x^2\log(s/x)+(x^2-s^2)/2.
$$

Here $s\ge2$ by the shared lower bound, and $0\le d<1+a\le3/2$. Three elementary estimates suffice.

1. The harmonic remainder is between $1/[2(s+1)]$ and $1/(2s)$. Sum the identity
   $\log(1+1/j)-1/(j+1)=\int_0^1 (1-t)/[(j+t)(j+1)]\,dt$
   from $j=s$ onward. The denominator lies between $j(j+1)$ and $(j+1)^2$. Use an integral lower bound on the resulting sum of reciprocal squares and telescope the upper bound.
2. For $0<y\le1$, $(y-1/y)/2\le\log y\le(y^2-1)/2$ by differentiation. With $y=s/x$ this gives $-d^2(1+d/(2s))\le\phi\le0$.
3. The outer witness gives $ax^2\le(1+a)^2(2+a)\le45/8$, so $sa\le xa<2$. Also $\sum 1/[m(m+a)]<5/3$, by bounding the tail from 2 onward by the telescoping sum of $1/[(m-1/2)(m+1/2)]$.

Consequently $D\le x+d^2/(2s)-1<x$. In the other direction, $x^2/[2(s+1)]-s/2>-1/2$, giving $D>-99/32-1/2-1-2-75/8=-511/32>-16$.

**Which rates persist?** Since $uv=K+1$ and $u\le\sqrt{K+1}$,

$$
\frac{x^2}{K}=(1+a)(1+u/K)(1+(1+a)/u)
=1+1/u+O(K^{-1/2}).
$$

Thus $N/(K\log K)=(1+1/u)/2+O(1/\log K)$ uniformly. Its possible subsequential limits are exactly

$$
\boxed{\left\{\tfrac12\right\}\ \cup\
\left\{\tfrac12(1+1/u): u=1,2,3,\ldots\right\}.}
$$

A bounded sequence of smaller factors has a constant subsequence. An unbounded one has a subsequence tending to infinity. Conversely, square successors $K+1=t^2$ give the limit $1/2$. For any fixed positive $u$, take $K+1=up$ with primes $p>u$ tending to infinity. Every divisor at most $\sqrt{up}<p$ divides $u$, so the closest pair has smaller factor exactly $u$. This realizes every other displayed limit. In particular prime successors and square successors approach different leading coefficients.
