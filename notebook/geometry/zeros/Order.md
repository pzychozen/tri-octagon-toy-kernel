# The complete crossing order for the staggered 3B path

[Interval certificate](arb/order.py) · [Recorded output](arb/order.txt) · [Clock convention](../exchange/proof/Paths.md) · [Orbit verifier](../exchange/native/certify.py)

**The number of events changes twice before the exchange switches to a return.** In both of the first two transitions the same pair of sides becomes equal at a tangency. Each tangency adds two crossings in opposite directions. At the third transition six tests change order together and the number of test hits stays at 40.

This classification covers the entire range $0\le d\le 1/27$ for one specified interpolation of the unstable relative return 3B. Here $d$ is the maximum spread between the sites’ progress fractions during the amplitude stage. There is no physical time scale in the calculation.

## Three thresholds

Count a hit whenever one of the six test functions is zero. For simultaneous hits, count one instant but record every test. Updates are numbered **1, 2, 3**. Each local time is measured from zero to one on its own amplitude stage.

| Threshold in increasing order | Spread $d$ | Update | Local time | Event |
|---|---:|---:|---:|---|
| $d_1$ | 0.035707345080495279 | 2 | 0.448105480710062 | $A=B>C$ tangency |
| $d_2$ | 0.036250690937176559 | 1 | 0.448176959432682 | $A=B>C$ tangency |
| $d_*$ | 0.036608872363397297 | 2 | 0.441710622199024 | $A=B=C$, origins merge |

Decimals in the tables are rounded. The thresholds denote the exact roots isolated in the [output](arb/order.txt). Each spread above has absolute display error less than $10^{-18}$.

| Spread | Hits by update | Distinct instants | Winding of $Z$ | Observers |
|---|---|---:|---:|---|
| $[0,d_1)$ | 12, 12, 12 | 36 | −3 | Exchange |
| $d_1$ | 12, 13, 12 | 37 | −3 | Exchange |
| $(d_1,d_2)$ | 12, 14, 12 | 38 | −3 | Exchange |
| $d_2$ | 13, 14, 12 | 39 | −3 | Exchange |
| $(d_2,d_*)$ | 14, 14, 12 | 40 | −3 | Exchange |
| $d_*$ | 14, 14, 12 | 35 | Undefined | Merger |
| $(d_*,1/27]$ | 14, 14, 12 | 40 | −2 | Return |

The isolated tangencies count as one hit each, with no crossing. At $d_*$ all six tests have simple zeros in local time at one instant. There are $40-6+1=35$ distinct instants.

## Which events change order?

Write $A,B,C$ for the **squared** side lengths opposite vertices 0, 1, 2. Let $\mu A$ mean $B+C-2A=0$ and $=A$ mean $B-C=0$, with the other four tests obtained by cycling the letters. Let

$$
Z=B+C-2A+i\sqrt3(B-C),\qquad
\omega=e^{2\pi i/3}.
$$

For each of $Z,\omega Z,\omega^2 Z$ use the real part as the mean test and the imaginary part as the equality test. A companion is the unused component at that event. Its sign distinguishes the two rays of the line. The output encodes each test followed by the companion sign and then the sign of the time derivative. Thus `=A+-` is a downward crossing of the positive real ray of $Z$.

Within each open range of the table, all events retain their relative order and both signs. The endpoints $0$ and $1/27$ share the order of their adjacent ranges. At $d_1$ and $d_2$ each new pair consists of a downward and an upward crossing of the same positive ray of $\omega^2 Z$. At $d_*$ the only change to the event list away from the merger itself is the following block.

| Range | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---|---|---|---|---|---|
| $d_2<d<d_*$ | `muA--` | `=B+-` | `muC++` | `=A-+` | `muB--` | `=C+-` |
| $d_*<d\le1/27$ | `=C--` | `muB+-` | `=A++` | `muC-+` | `=B--` | `muA+-` |

Every test in the block changes ray and keeps its derivative sign. In particular $=A$ adds one upward crossing of the positive real ray. The three downward crossings remain. This changes the winding from $-3$ to $-2$. The source identity $Z=18a\bar b$ gives $Z/|Z|=(a/b)/|a/b|$ wherever the modes are nonzero. The maximizing offset in the frame of $b$ squares to $-2a/b$. Hence odd winding exchanges the two continuously tracked origins after undoing the common rotation.

## How the certificate covers the continuous range

The [seven-variable orbit verifier](../exchange/native/certify.py) encloses the initial labelled state and its return rotation for the second period-three seed. The calculation uses Arb with the historical Paper G parameter enclosures. The input doubles only initialize the solver. This route uses the Fourier modes directly, with the same underlying arithmetic library as the five-variable approach.

Let $P$ be the simultaneous prestage and $h=P-z$. With $a(z)=(z_0+\omega z_1+\omega^2z_2)/3$ and $b$ defined by swapping $\omega,\omega^2$, put $u=a(h)$, $v=b(h)$ and $e=h_0/3$. On each amplitude stage the two modes are

$$
a_0+tu-se,\qquad b_0+tv-se,\qquad s=dW(t).
$$

The first site uses progress $t-s$, the other sites use $t$. Use the clipped cubic $S(x)=3x^2-2x^3$ on $[0,1]$ with constant extensions 0 and 1. Set $L(t)=S(18t)S(9-18t)$ and $W(t)=L(t)-L(1-t)$. The six panels have boundaries $0,1/18,4/9,1/2,5/9,17/18,1$. Since $|W'|\le27$, the clocks are strictly increasing throughout the stated range, including its upper endpoint where a speed vanishes only at isolated times. Larger $d$ gives some negative speed. Each kick uses its unchanged simultaneous angles with linear phase progress.

**Excluding changes in multiplicity.** Each test $F$ on the amplitude stage is quadratic in $(t,s)$. Substituting $s=dW(t)$ gives a polynomial on each panel. A multiple root requires $F=F_t=0$. On 574 rectangles the verifier excludes that conjunction by a direct interval evaluation or by bounding the variation of $F$ from the rectangle centre using the two partial derivatives. These rectangles cover all panels, tests and updates except two small boxes for $=C$. At panel joins the values and first derivatives agree.

**The two exceptional boxes.** In each box, $F_{tt}>0$, $F_d<0$, and $F_t$ is negative on the left edge and positive on the right. Therefore each $d$ has one interior minimum in time. Its value decreases strictly with $d$. Directed bisection brackets the minimizing time and proves opposite signs of the minima at the two spread endpoints. There is exactly one tangency in each box. The companion stays strictly positive. Each minimum creates two simple crossings as $d$ increases.

**Excluding other coincidences.** Distinct test lines meet only at $Z=0$. For the first mode to vanish, the unique candidate is

$$
t=-\frac{[a_0,e]}{[u,e]},\qquad
s=-\frac{[a_0,u]}{[u,e]},\qquad
[x,y]=\Im(\bar x y).
$$

The corresponding second-mode test uses $b_0,v$. All six denominators exclude zero. Five candidates violate $|s|\le1/27$. The sixth lies in the first plateau $W=1$ on update 2. There $s=d_*$ and $3|b|^2$ is the positive common squared side, approximately 0.936683850032039. The Jacobian determinant of $(\Re Z,\Im Z)$ in $(t,d)$ is strictly negative. All six $F_t$ exclude zero and the certified slopes $-F_d/F_t$ are distinct, giving the reversal in the table.

**Counting once per range.** At each of the five spreads $0,0.036,0.036608,0.036609,0.037$ the verifier isolates every simple crossing to an interval narrower than $2^{-44}$ on its stage. It checks strict signs at bracket endpoints, a nonzero derivative and a nonzero companion throughout each bracket. It excludes other hits by constant sign or strict monotonicity. Disjoint brackets certify the order. The kick paths and stage endpoints are independent of $d$, so these checks also rule out any change in their counts. No test vanishes at a stage endpoint.

By the implicit function theorem, simple roots persist locally. Compactness excludes the appearance of more roots away from those neighborhoods. On a connected parameter range without a multiple root or a line coincidence, the ordered list and its signs are consequently constant. This extends the five certified samples to the whole table. The root count at the merger uses simplicity of each individual test. The observer label has no unique continuation there.

## How fast the gap closes

Let $L$ be the actual separation of the two maximizing origins in native triangle units. Since $q^2=-2ab$ and $Z=18a\bar b$,

$$
L^2=4|q|^2=\tfrac49 |Z|.
$$

Let $\ell(d)$ denote the **smallest** separation over all six stages of the three-update path, including both amplitude stages and kicks. Write $T=Z_t(t_*,d_*)$, $D=Z_d(t_*,d_*)$ and $J=\Im(\bar T D)$. Both $T$ and $J$ are nonzero. With $\eta=d-d_*$ the result is

$$
\boxed{\ell(d)=\frac23\sqrt{\frac{|J|}{|T|}}\sqrt{|\eta|}
        +O(|\eta|^{3/2}).}
$$

The [interval calculation](arb/order.txt) gives a leading coefficient of approximately **3.82198714** on both sides of the threshold. The event order distinguishes the sides even though this leading gap has the same magnitude.

To see why the local calculation gives the minimum on the entire path, remove a small open time interval around the unique merger. At $d_*$ the complement is compact with strictly positive gap. A uniform positive lower bound persists there for nearby spreads. Within the interval $W=1$, so $Z$ is polynomial in time and spread. At the merger the second time derivative of $|Z|^2$ is $2|T|^2>0$. Shrinking the interval if needed, strict convexity and the implicit function theorem give one minimizing time near $t_*$. It satisfies

$$
t_{\min}(d)=t_*-\frac{\Re(\bar T D)}{|T|^2}\eta+O(\eta^2).
$$

Its derivative at $d_*$ is approximately $0.58159354$. Substitution leaves the component of $D$ perpendicular to $T$ in the linear term of $Z$. This component has length $|J|/|T|$, giving the stated expansion. At the critical spread itself, varying only the local time gives $L(t,d_*)\sim \tfrac23\sqrt{|T|}\sqrt{|t-t_*|}$ with coefficient approximately $3.71066362$.

## Reproduction

From the `zeros` directory, with Python 3.11, `python-flint==0.9.0` and `mpmath==1.3.0`, run

~~~sh
python -B arb/order.py
~~~

Use `--exchange PATH` to point to a separate checkout of the [exchange directory](../exchange/). The script reads its native verifier, seeds and parameter receipts. It writes only to standard output. Keep Python assertions enabled. The root isolation and sign tests are interval results. The continuation argument is mathematical and is separate from the Lean algebra.
