# Which inner marks come closer to the summit after step 322?

Let $d=R-h$ be the **vertical shortfall** from the smaller semicircle's summit to the two marks at height $h$. Use the arithmetic length unit throughout. This distance is distinct from the horizontal distance between those marks and from the difference between the two radii.

**Theorem.** In either panel, for every integer $k>322$,

$$
0<d\le 6119-\sqrt{37338477}
\quad\Longleftrightarrow\quad
k=t(t+1)-1,\qquad 18\le t\le68,\quad t\in\mathbb Z.
$$

There are exactly 51 later steps. The first is 341, the last is 4691, and each gives a strict improvement over step 322. The final positive hit has marks 4691 units apart horizontally. Centered starts have $d=0$ and are excluded. This is an elementary written proof using the first-event formulas. The numerical scan is a separate check.

## A common coordinate formula

For the first shared height, $x\le y$ are the closest positive factors of $k+1$. For the first Euler overcount, they minimize $xy(k+x)(k+y)$ over $2\le x\le y<k$ with $xy\equiv1\pmod k$. The two panels agree if $k+1$ is composite. See the [first-height result](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/d30b9180266a5ce170571b691b2dff3bba6445fa/lean/SRG_III.md) and [Euler result](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/d30b9180266a5ce170571b691b2dff3bba6445fa/lean/SRG_EULER.md).

Write $l=y-x$, $P=xy$. The inner sides are $P+kx$ and $P+ky$. The radius, horizontal offset and shortfall obey

$$
R=P+k\sqrt{P+l^2/4},\qquad X=kl/2,\qquad
d=\frac{X^2}{R+\sqrt{R^2-X^2}}.
$$

For exact comparisons with $p/100<R$, the sign of $d-p/100$ equals the sign of $D(p)=(100X)^2-p(200R-p)$, by squaring the positive quantities $R-p/100$ and $h$.

| $k$ | $2R$ | $2X$ | $p$ | $D(p)$ | $D(p+1)$ |
|---:|---:|---:|---:|---:|---:|
| 322 | 12238 | 644 | 847 | 998809 | −223296 |
| 4691 | 652051 | 4691 | 843 | 46513849 | −18689564 |
| 4829 | 680891 | 4829 | 856 | 14565636 | −53521751 |

Thus $8.43<d_{4691}<8.44<8.47<d_{322}<8.48<8.56<d_{4829}<8.57$.

## Geometry

Set $P=k+1$. For $l>0$ the shortfall strictly increases in $k$ at fixed $l$, and in $l$ at fixed $k$. To see both at once, put

$$
A=\frac{k+1}{k^2l^2},\qquad B=\sqrt{\frac{A}{l^2}+\frac1{4k^2l^2}}.
$$

Then $R/(k^2l^2)=A+B$ and

$$
\frac1{4d}=A+B+\sqrt{A^2+2AB+A/l^2}.
$$

Every term on the right strictly decreases in either variable separately. At 322 the factors are 17 and 19, so $l=2$. Any later positive hit therefore has $l=1$. Consecutive factors are automatically closest and give exactly $k=t(t+1)-1$. The first such step above 322 is $18\cdot19-1=341$. The exact comparisons at $68\cdot69-1$ and $69\cdot70-1$ finish the geometric proof. Every step obtained has composite $k+1$, so the Euler panel also gives these hits.

## Excluding extra Euler hits

Suppose $k>322$ and $k+1$ is prime. Then $k$ is even, both inverse residues are odd, and $l$ is even. Assume $0<d\le d_{322}<8.5$. As $R<2k^2$, we have

$$
d>\frac{k^2l^2}{8R}>\frac{l^2}{16}.
$$

This leaves $l=2,4,6,8,10$. Put $a=l/2$. The inverse condition gives $(x+a)^2\equiv1+a^2\pmod k$.

**When $l\ne6$**, the right side is 2 modulo 3, which cannot be a square modulo 3. Hence $3\nmid k$. Primality of $k+1$ forces $k\equiv1\pmod3$. The competing inverse pair $3,(2k+1)/3$ gives

$$
Pk^2 < P(k+x)(k+y)
\le \frac{(2k+1)(k+3)(5k+1)}{3}<4k^3.
$$

The last inequality follows from $37k^2+22k+3<2k^3$ for $k>322$. Hence $P<4k$ and $R/k<4+\sqrt{4k+25}<k/5$. For $l\ge4$ this forces $d>5l^2/8\ge10$.

For $l=2$ the congruence $(x+1)^2\equiv2\pmod k$ rules out $4\mid k$, so $k\equiv2\pmod4$. Also $P=mk+1$ with $m=2$ or $3$, since $P<4k$ and $k+1$ is prime. But $(x+1)^2=mk+2$ would be 6 modulo 8 for $m=2$, or 2 modulo 3 for $m=3$. Neither is a square.

**When $l=6$**, the congruence gives $(x+3)^2\equiv10\pmod k$. Since 3 is a nonsquare modulo 7, we have $7\nmid k$. Pair 7 with its least positive inverse modulo $k$. That inverse lies strictly between 1 and $k$, giving $Pk^2<14(k+7)k^2$. Thus $P<15k$ and $R/k<15+\sqrt{15k+9}<k/3$. This forces $d>3l^2/8=13.5$.

Both radius estimates follow by squaring, using $4<k/30$, $4k+25<k^2/36$, $15<k/12$ and $15k+9<k^2/16$ for $k>322$. All possibilities lead to a contradiction. This excludes every extra positive Euler hit at larger steps.
