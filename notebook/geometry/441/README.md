# Why 441 and 900 go together

[Earlier transition study](../../SRG_33/euler/transitions/README.md) · [Exact integer replay](reopening.py) · [Original square-step theorem](../../../lean/TriOctagon/SRGReopening.lean)

**441 and 900 are the only qualifying steps with smaller factor 17.** There is no upper limit on the step in that statement. A different question about the same pair of circles explains how the sequence can continue indefinitely. Hold the factor sum two units above its lower reference value. The qualifying steps are then exactly $4m^8$ for $m\ge 2$, starting at 1,024.

## Which distance is square?

At the first shared height for an integer step $K$, choose positive factors $u<v$ with $uv=K+1$ and the smallest possible sum. The two possible diameters come from the length pairs

$$
\big(uv,(K+u)(K+v)\big),\qquad
\big(u(K+v),v(K+u)\big).
$$

The products agree. Subtracting the sums gives the diameter difference $K^2$, twice the radius gap. Subtracting the two lengths in the second pair gives the horizontal separation $S=K(v-u)$ of the two inner starts.

After observing 441, the [earlier study](../../../lean/SRG_TRANSITIONS.md) asked which square steps $K=n^2$, $n\ge 2$, also have an integer square quotient $K^2/S=b^2$ with $b>1$. Equivalently,

$$
K=b^2(v-u),\qquad S=\big(b(v-u)\big)^2.
$$

The first three examples illustrate the two tests below. The last column gives the **excess** $p=u+v-2n$.

| $K$ | $n$ | Closest factors of $K+1$ | $S$ | $K^2/S$ | $p$ |
|---:|---:|:---:|---:|---:|---:|
| 441 | 21 | 17 × 26 | 63² | 7² | 1 |
| 900 | 30 | 17 × 53 | 180² | 5² | 10 |
| 1,024 | 32 | 25 × 41 | 128² | 8² | 2 |

These exhaust the qualifying steps through 1,024. For each one $K+1$ is composite and the closest factors are unequal. By the [earlier shared-height result](../../../lean/TriOctagon/SRGTransition.lean), the first shared squared height equals the first overcount in the product over atoms, with four ordered geometric starts.

## Fix the smaller factor

Substitution of $K=uv-1$ gives

$$
(b^2-u)(v-u)=u^2-1.
$$

For $1<u<v$, this gives $u<b^2\le u^2+u-1<(u+1)^2$. The search can stop at $b=u$. Conversely, take any positive divisor $c$ of $u^2-1$ with $u+c=b^2$. Set $d=(u^2-1)/c$, $v=u+d$ and $K=b^2d$. This produces a solution of the quotient equation. The square-step and closest-pair conditions can be checked afterwards.

At $u=17$, the only possible divisors of 288 satisfying this condition are 8 and 32. They give $d=36$ and $9$ respectively, hence $K=900$ and $441$. Both satisfy the geometric requirements.

## Fix the excess

The inequality $(u+v)^2\ge4(n^2+1)$ forces $p\ge1$. Since $b^2$ divides $n^2$, write $n=ab$. Then $v-u=a^2$ and subtracting $4uv$ from $(u+v)^2$ gives

$$
4pab=a^4+4-p^2.
$$

**For every fixed positive $p$ except 2, there are only finitely many solutions.** The positive integer $a$ divides $|p^2-4|$. Each such divisor gives at most one candidate via

$$
b=\frac{a^4+4-p^2}{4pa},\qquad n=ab,\qquad
u=\frac{2n+p-a^2}{2},\qquad v=u+a^2.
$$

Keep integral $b>1$ and positive integral $u$, then check minimality of the sum. It suffices to exclude divisors $x$ of $n^2+1$ in the interval $u<x\le n$. Indeed, if $xy=uv$ and $x\le u<v$, then $x(x+y-u-v)=(u-x)(v-x)\ge0$.

### Why two is exceptional

For $p=2$ the equation becomes $8b=a^3$. Thus $a=2m$, $b=m^3$ and $m\ge2$. Conversely each such $m$ gives

$$
\begin{aligned}
n&=2m^4,& K&=4m^8,\\
u&=2m^4+1-2m^2,&v&=2m^4+1+2m^2,\\
S&=(4m^5)^2,&K^2/S&=m^6.
\end{aligned}
$$

The product $n^2+1$ is odd. Every factor sum is even and greater than $2n$, so this sum of $2n+2$ is minimal. The first three steps are **1,024, 26,244 and 262,144**.

There is a second reason these steps stand out. For any factorization of $n^2+1$ with $v-u=4m^2$, the sum is even, giving

$$
4(n^2+1)+16m^4=(u+v)^2\ge(2n+2)^2.
$$

Thus $n\le2m^4$, with equality precisely at excess 2. This bound requires no assumption on the quotient.

### All excesses through ten

The identity $pu=(n-u)^2+1$ forces $-1$ to be a square modulo $p$. The moduli 3, 4 and 7 fail this test, excluding their multiples 6, 8 and 9 as well. The quotient equation and minimality test give the full list.

| Excess $p$ | All possible $n$ | Closest factors | $b$ |
|---:|---:|:---:|---:|
| 1 | 21 | 17 × 26 | 7 |
| 2 | $2m^4$ for $m\ge2$ | $(2m^4+1-2m^2)(2m^4+1+2m^2)$ | $m^3$ |
| 5 | 119 | 97 × 146 | 17 |
| 5 | 9,723 | 9,505 × 9,946 | 463 |
| 10 | 30 | 17 × 53 | 5 |
| 10 | 516 | 449 × 593 | 43 |

The answer changes with the condition. Fixing the smaller factor at 17 pairs 900 with 441. Fixing the excess at 10 pairs 900 with $516^2=266{,}256$. At excess 5 the larger solution has factor difference $9946-9505=441$. Here 441 measures a difference between factors.

## How fast does this family grow?

As a counting corollary, let $C_P(X)$ count qualifying steps $K\le X$ with excess at most $P$. For $X\ge0$,

$$
C_{10}(X)=\max\left(0,\left\lfloor(X/4)^{1/8}\right\rfloor-1\right)
+\#\{n\in\{21,30,119,516,9723\}:n^2\le X\}.
$$

The first term counts integers $m\ge2$ with $4m^8\le X$. The five other steps are disjoint from that family because the minimum sum uniquely determines the excess at each step. More generally, for any **fixed** integer $P\ge2$, the divisor argument gives only finitely many additional steps, so $C_P(X)=(X/4)^{1/8}+O_P(1)$. The unrestricted count as the excess grows with $X$ remains outside this argument.

## Proofs and replay

- [SRGReopeningPairs](../lean/modules/SRGReopeningPairs.lean) proves the divisor law and converse, the classification at 17, and the list through 1,024.
- [SRGReopeningFamily](../lean/modules/SRGReopeningFamily.lean) proves the infinite family, the extremal bound and the classification at excess at most two.
- [SRGReopeningExcess](../lean/modules/SRGReopeningExcess.lean) proves the finite reduction at $p\ge3$ and both directions of **through_ten** for all $n\ge2$. The counting corollary above follows on paper.

Run **python -B reopening.py** in this directory with standard Python 3. The script checks the two fixed-factor witnesses, scans square steps through 1,024, exhausts the finite excess cases through ten and samples the first three terms for $p=2$. It also checks the counting formula before and at every square from $2^2$ through $10{,}000^2$ by a separate descending divisor search. It finds 12 qualifying steps with excess at most ten through 100 million. The infinite statement rests on the proof.
