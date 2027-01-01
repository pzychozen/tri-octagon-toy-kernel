# From shell counts to certified zeros through height 32

The calculation counts zeros in the entire rectangle $0\leq\Re s\leq1$, $0\leq\Im s\leq T$. It also tests whether nonnegative shell counts and the same reflection force individual zeros onto the symmetry line. Each original lattice supplies a counterexample to that implication.

| Target | $T=16$ | $T=18$ | $T=32$ |
|---|---:|---:|---:|
| $\zeta(s)$ | 1 | 1 | 4 |
| $L(\Delta,s+11/2)$ | 2 | 3 | 9 |

All 13 zeros through height 32 are simple and lie on $\Re s=1/2$. The boundaries are zero-free. [Exact decimal box centers](results.json) give a square of half-width $10^{-16}$ about each point. The last displayed digits specify the centers, with enclosure accuracy given by the half-width.

Run **python count.py** with Python 3.11 or later and python-flint 0.9.0. Compare stdout as JSON with [results.json](results.json). The [program](count.py) takes no data files, zero ordinates or values of special $L$-functions. It uses integer polynomial arithmetic, elementary exponentials, arguments and 448-bit real and complex ball arithmetic. The result depends on the classical identities below, the implementation and the interval library. It is a bounded computer-assisted proof. No all-height theorem follows.

## Inputs and analytic identification

Use the rank-24 lattices $A=E_8^3$ and $B=\Lambda_{24}$, with shell energy $\|v\|^2/2$. The embedded physical blocks $\sqrt2 E_8$ are rescaled before taking their direct sum. For one $E_8$ block use coordinates $(m+2t_i)/2$, $m=0,1$, with even $\sum t_i$. For $B$ use $(m+2d_i+4t_i)/\sqrt8$ with $\sum t_i\equiv m\bmod 2$. The Golay weights $0,8,12,16,24$ have multiplicities $1,759,2576,759,1$. Each coordinate contributes its raw squared numerator as a polynomial exponent. Averaging the products weighted by $\epsilon^{\sum t_i}$ or $\epsilon^{\sum t_i+m}$ over $\epsilon=\pm1$ imposes the parity constraint. The energy divisors are 8 and 16 respectively. The $E_8$ polynomial is cubed after projection.

The classical level-one theta identities from even unimodularity, the weight-12 basis and the first shell give

$$
D=\Delta=(\Theta_A-\Theta_B)/720,\qquad
E=E_{12}=(91\Theta_A+600\Theta_B)/691.
$$

For $n>0$ their coefficients are $\tau(n)$ and $(65520/691)\sigma_{11}(n)$. The code checks all 32 by the logarithmic derivative of the product for $\Delta$ and by divisor sums. These identities for all shells are analytic inputs.

For either form $f$ let $a_n$ denote its coefficients. With $u=6+w$, folding its constant-subtracted Mellin integral at 1 by modular inversion, then putting $t=e^x$, gives

$$
M_f(6+w)=\frac{12a_0}{w^2-36}
+\int_0^\infty e^{6x}\sum_{n\ge1} a_n e^{-2\pi n e^x}
(e^{wx}+e^{-wx})\,dx.
$$

Packing below gives absolute Dirichlet convergence for $\Re u>13$. Termwise integration there identifies $M_D(u)$ with $\Gamma(u)(2\pi)^{-u}L(\Delta,u)$ and $M_E(u)$ with $(65520/691)\Gamma(u)(2\pi)^{-u}\zeta(u)\zeta(u-11)$. Locally uniform convergence of the folded integral gives continuation. For $\zeta$ one can use independent Euler–Maclaurin continuation. No prime bound for $\tau$ is needed.

We count $F_D(w)=M_D(6+w)$ at $w=s-1/2$ and $F_E(w)=(w^2-36)M_E(6+w)$ at $w=s+5$. The latter cancels both poles and has value 12 at $w=6$. The gamma factor has no zeros, and $\zeta(s+11)$ is nonzero by its absolutely convergent Euler product. Multiplicities therefore agree with the targets.

For $D$, evenness in $w$ and conjugation give the target reflection. For $0<\Re s<1$, $M_E(11+s)=M_E(1-s)$ compares $\zeta(s)$ with $\zeta(1-s)\zeta(-10-s)$ up to regular nonzero factors. The extra factor is nonzero because $M_E(-10-s)=M_E(22+s)\ne0$ by the Euler product, with no gamma or zeta pole at the arguments on the left. Thus the reflection preserves multiplicities for $\zeta$ too. Conjugation gives the equal-height pairing $s\mapsto1-\bar s$. Each symmetric square has count one, which forces its unique zero to be fixed. This step needs no previously assumed zeta functional equation.

## Uniform polynomial enclosure

Work on $|\Re w|\le6$, $|\Im w|\le32$, so $|w|<33$ and $|w^2-36|\le1125$. Compute a polynomial for each integral. The total analytic error is less than $10^{-52}$ for each target after pole cancellation. Numerical roundoff is enclosed separately. Here are the four errors before multiplication by at most 1125.

1. **Omitted shells.** Packing disjoint balls of radius $1/\sqrt2$ inside the ball of radius $\sqrt{2n}+1/\sqrt2$ gives $|a_n|\le3^{24}n^{12}$ by the two coefficient combinations. For $n\ge33$ each folded power in the original $t$ variable is bounded by $t^{11}$, so its integral against $e^{-2\pi nt}$ is at most $e^{-2\pi n}/(2\pi n-11)<400^{-n}$. A successive ratio below $1/2$ gives $4\cdot3^{24}33^{12}/400^{33}$ for both powers together.
2. **Far tail.** Let $C=3^{24}32^{13}$. For the retained terms $x\ge4$ implies $t>54$. Using $t^{11}\le54^{11}\exp(11(t-54)/54)$ and $e^{-324}<10^{-140}$ bounds the tail by $2C54^{11}10^{-140}$.
3. **Local Taylor approximation.** Divide $[0,4]$ into 16 intervals of half-width $1/8$. In each complex disk of radius 1 about an interval midpoint, $\Re(e^x)>0$ and $|e^{6x}|<10^{14}$. Hence the retained kernel $g(x)=e^{6x}\sum_{n=1}^{32}a_n e^{-2\pi n e^x}$ has modulus below $10^{46}$. Use 136 Taylor terms for $g$ at each midpoint. Cauchy estimates, both signs and $e^{24}<10^{11}$ give an integrated bound $8(8/7)10^{46}8^{-136}10^{11}$.
4. **Exponential approximation.** The local polynomial is bounded by $2\cdot10^{46}$. For $|wx|\le132$, using 640 terms of each exponential costs at most $8(2\cdot10^{46})10^{58}132^{640}/640!$ in total. The program integrates the polynomial exactly up to ball arithmetic. For midpoint $b$ and $v=x-b$, the moments of $v^j$ are zero for odd $j$ and $2(1/8)^{j+1}/(j+1)$ otherwise. Multiplying the centered generating series by $e^{bw}$ through degree 639 converts to the moments of $x$. Doubling even powers and dropping odd ones combines both signs.

## Boundary and box certification

On each straight boundary segment with midpoint $m$ and half-length $r$, translate the polynomial to $P(m+z)=\sum b_j z^j$. Accept only when

$$
|b_0|>\epsilon+\sum_{j\ge1}|b_j|r^j,
$$

where $\epsilon$ bounds the analytic error. Otherwise bisect. The polynomial image stays in a disk avoiding the origin, so the principal argument of the endpoint ratio gives the true change of argument on that segment. Rouché's theorem transfers the polygonal-domain count to the analytic target. The program encloses the sum divided by $2\pi$ and requires a unique integer. It counts full rectangles first, subdivides by height, then proposes centers by unconstrained complex Newton steps starting at $\Re s=3/8$. Each small square requires a fresh count one. Disjointness and exhaustion follow from strict containment in separate height bands and the total counts.

## Controls from the original lattices

For $0\le a\le1$ take $f_a=a\Theta_A+(1-a)\Theta_B=E+cD$ with $c=720a-65520/691$. Its pole-cancelled transform is $F_E(w)+c(w^2-36)F_D(w)$. The uniform error is below $10^{-45}$. All members have nonnegative shells, positive values on the imaginary axis and the same weight-12 reflection. For the two lattices the Dirichlet series are their Epstein zeta functions in shell-energy units. Replacing shell energy by squared norm only multiplies the series by $2^{-u}$.

| Input | Approximate real parts in $u$ | Common height |
|---|---|---:|
| $A$ alone | 2.90780117 and 9.09219883 | 14.64704991 |
| $B$ alone | 0.59775312 and 11.40224688 | 31.71490393 |
| $(9\Theta_A+59\Theta_B)/68$ | 5.87540111 and 6.12459889 | 0 |

These are examples. Both members of each pair have separate one-zero certificates at the full precision in [results.json](results.json), with the same $10^{-16}$ half-width. Conjugation fixes the two real zeros by uniqueness. The lattice examples were found by a coarse integer grid of starting points.

There is also a whole interval of mixtures with real zeros strictly inside $5.5<u<6.5$ away from 6. On $0\le w\le1/2$ the coefficient $(w^2-36)F_D(w)$ of $c$ is negative since $\Delta(it)>0$ for $t>0$ by its product. The certified value at $w=0,c=12/25$ exceeds $10^{-4}$, while that at $w=1/2,c=9/25$ is below $-3\cdot10^{-4}$. Thus for every $9/25\le c\le12/25$ the intermediate value theorem gives a positive $w<1/2$ and reflection gives its negative. This is a convex mixture of the two theta series. It need not be the theta series of a single lattice.

Off-axis Epstein zeros are a known phenomenon, including in [studies of hypercubic lattices](https://arxiv.org/abs/1909.07112). The examples here test these specific rank-24 inputs. They show why nonnegative shells and modular reflection alone cannot establish pointwise fixation. They do not contradict any conjecture for the primitive targets.
