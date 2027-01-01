# A finite certificate for the shifted classical moments

Supplement to the spectral tests of Addendum A, 1 January 2027.

## Statement

Use the classical completed function
\[
 \xi(s)=\tfrac12 s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s),\qquad s(z)=2+\frac{3z}{1-z}.
\]
Let \(c_m=[z^m]3(\xi'/\xi)(s(z))\). These coefficients are real. The middle SRG output on the three consecutive coefficients \(h_{m-2},h_{m-1},h_m\) of \(d\log\xi(s(z))/dz\) is \(c_m\), because \(s'(z)=3/(1-z)^2\). Missing negative coefficients are zero. Define
\[
 M=2c_0,\quad B=M(6M-4c_1-2c_2)/3,\qquad
 E_m=\tfrac13\sum_{0\le i<j\le2}(c_{m+i}-c_{m+j})^2.
\]

The supplied arithmetic establishes the following finite assertions without a zero table or an assumption about zero locations.

* \(M,B>0\). For \(1\le m\le64\), \(|c_m|<993M/1000\). For \(1\le m\le62\), \(E_m<424B/1000\).
* Put \(b_0=M\) and \(b_j=c_j\) for positive \(j\). The real symmetric matrix \([b_{|i-j|}]_{0\le i,j\le64}\) is strictly positive definite.

For orientation, the enclosing intervals for M and B are

| Quantity | Lower endpoint | Upper endpoint |
|---|---|---|
| M | 0.414397389180004057350995515575 | 0.414397389180004057350995515576 |
| B | 0.004877039710311713645235543316 | 0.004877039710311713645235543317 |

The accompanying [independent derivation](../shells/independent/spectral/FIRST_PASS.md) explains why the unrelaxed bounds \(|c_m|\le M\), \(E_m\le B\), or positive semidefiniteness at all orders would suffice. The extra numerical margins here concern these finite ranges only. The calculation provides no uniform bound at larger indices. It makes no assertion about general representations.

## Reproduce

Use Command Prompt with this directory current.

~~~cmd
conda activate torment
python -B certify.py
~~~

The default replay computes everything from integers and compares the resulting JSON byte for byte with [enclosures.json](enclosures.json). An explicit `--write` regenerates that file. There are no external data inputs or third-party Python dependencies. Python 3.10 or newer suffices. This is a computer-assisted interval argument, separate from any Lean verification.

## Arithmetic model

All intervals have integer endpoints in units \(1/U\), \(U=2^{1280}\). Addition and sign reversal are exact. Multiplication takes all four endpoint products and rounds the minimum down and the maximum up after rescaling. Division checks a strictly positive denominator interval and bounds all four corner ratios in the same manner. For a square the minimum is zero when the interval crosses zero. The enlargement operation adds a symmetric radius at least as large as the stated analytic error. Rational inclusions use integer floor and ceiling. No binary floating-point or external table participates. The JSON stores both integer numerators of each \(c_m\) and outward-rounded decimal displays. The decimal displays alone are much too coarse to check the matrix assertion.

## Eta and explicit complex Taylor tails

Write \(s=2+u\), \(\eta(s)=(1-2^{1-s})\zeta(s)\). For \(\Re s>1\),
\[
 A_j(s)=\sum_{h=0}^j(-1)^h{j\choose h}(h+1)^{-s}
       =\frac1{\Gamma(s)}\int_0^\infty t^{s-1}e^{-t}(1-e^{-t})^j\,dt,
 \qquad \eta(s)=\sum_{j=0}^{\infty}2^{-j-1} A_j(s).
\]
The integral follows by expanding the finite power. Summing the geometric series inside it multiplies \(e^{-t}\) by \(1/(1+e^{-t})\). Expanding the latter against \(e^{-t}\) gives the alternating Dirichlet series with absolute convergence of the integrated terms in this half-plane.

On \(|u|\le1/2\) put \(\sigma=\Re s,\ y=\Im s\). The integral gives \(|A_j(s)|\le\Gamma(\sigma)/|\Gamma(s)|\). Euler's limit for the gamma function yields
\[
 \frac{\Gamma(\sigma)}{|\Gamma(\sigma+iy)|}
 =\prod_{r\ge0}\left(1+\frac{y^2}{(\sigma+r)^2}\right)^{1/2}
 \le \exp\!\left(\frac{y^2}2\sum_{r\ge0}(\sigma+r)^{-2}\right)<2.
\]
Indeed \(\sigma\ge 3/2\), \(|y|\le1/2\), and \(\sum_{m\ge1}m^{-2}<2\) by integral comparison. For clarity, the limit used here follows by integrating \(t^{s-1}(1-t/N)^N\) from 0 to \(N\). Repeated integration by parts gives \(N^s N!/[s(s+1)\cdots(s+N)]\), and domination by \(t^{\sigma-1}e^{-t}\) gives the limit.

Truncate after \(J=1080\) inclusive. The function tail has size at most \(2^{-J}\) on the circle. Cauchy's estimate gives the coefficient error \(2^{k-J}\) at degree \(k\), used through \(k=65\). At real integers \(n\ge2\), the integral gives \(0\le A_j(n)\le1\), so the eta value error is at most \(2^{-J-1}\). Divide by \(1-2^{1-n}>0\) for \(\zeta(n)\).

The finite eta sum can be collected by \(h\). Its weight on \((h+1)^{-s}\) is
\[
 (-1)^h 2^{-J-1}\sum_{\ell=h+1}^{J+1}{J+1\choose\ell}.
\]
To see this, count binary strings of length \(J+1\) having at least \(h+1\) ones by the position \(j+1\) of the \((h+1)\)st one. This gives the equivalent numerator \(\sum_{j=h}^J{j\choose h}2^{J-j}\). Multiply the weight by \((h+1)^{-2}(-\log(h+1))^k/k!\) for the Taylor coefficients. Integer eta values through 208 use the same weights.

## Constants and the logarithmic derivative

The logarithm of a positive integer is reduced to \(\log 2\) and the logarithm of a number in \([1,2]\). On that interval set \(t=(x-1)/(x+1)\). The first \(L=420\) terms of \(2\sum_{j\ge0} t^{2j+1}/(2j+1)\) have remainder bounded by \(9/(4\cdot3^{2L+1})\) using \(0\le t\le1/3\). For \(\pi\) use \(16\arctan(1/5)-4\arctan(1/239)\). The tangent of \(4\arctan(1/5)\) is \(120/119\), so subtracting \(\arctan(1/239)\) gives tangent one in the first quadrant. Each arctangent uses \(T=280\) terms with first-omitted-term bound \(1/((2T+1)n^{2T+1})\) for input \(1/n\). Then \(\log\pi=\log 2+\log(\pi/2)\).

Set \(N=32\) and \(H_j=\sum_{m=1}^j m^{-1}\). Euler's constant equals
\[
 H_{N-1}-\log N+
 \sum_{j=2}^{208}\frac{(-1)^j}{j}
   \left(\zeta(j)-\sum_{h=1}^{N-1}h^{-j}\right)+R.
\]
Expand \(1/m-\log(1+1/m)\) for each \(m\ge N\) and sum, using the telescoping logarithms. With \(p=209\), the alternating remainder and integral comparison give
\[
 |R|\le \frac1p\sum_{m\ge N} m^{-p}
 \le \frac{p-1+N}{p(p-1)N^p}.
\]

For a real Taylor series \(A(u)=\sum A_j u^j\), the coefficients of \(A'/A\) satisfy
\[
 d_k=\left((k+1)A_{k+1}-\sum_{j=1}^k A_j d_{k-j}\right)/A_0.
\]
Use this for \(\eta(2+u)\) and \(1-2^{-1-u}\) to obtain \(e_k\) and \(d_k\), respectively. Euler's gamma limit above gives
\(\psi(1+x)=-\gamma+\sum_{m\ge1}x/(m(m+x))\) by logarithmic differentiation. The differentiated difference series converges locally uniformly near 0. Expanding its summands gives \([x^k]\psi(1+x)=(-1)^{k+1}\zeta(k+1)\) for \(k\ge1\). Thus \(f_k=[u^k](\xi'/\xi)(2+u)\) is
\[
 (-1)^k(1+2^{-k-1})+e_k-d_k+
 \begin{cases}
 -(\gamma+\log\pi)/2 & k=0,\\
 (-1)^{k+1}\zeta(k+1)/2^{k+1} & k>0.
 \end{cases}
\]
The first two rational terms come from \(1/s+1/(s-1)\). Composing \(u=3z/(1-z)\) gives \(c_0=3f_0\) and \(c_m=3\sum_{j=1}^m 3^j{m-1\choose j-1}f_j\). Only coefficients through the stated degree enter. The final checks use integer cross multiplication and the computed interval endpoints.

## Strict matrix certificate

Let \(n=65\), \(T=[b_{|i-j|}]\), and \([\ell_j,h_j]\) enclose \(U b_j\) with integer endpoints. The code sets
\[
 \delta=n\max_j(h_j-\ell_j),\qquad
 A=[\ell_{|i-j|}]-\delta I.
\]
Then \(UT-A\) is positive semidefinite. Indeed the error before adding \(\delta I\) has quadratic form bounded in absolute value by \(\max(h_j-\ell_j)(\sum |x_i|)^2\le\delta\|x\|^2\).

To certify \(A\), let \(A_k\) be its leading submatrix of order \(k+1\). For each \(0\le k<n\) the program finds an integer vector \(v\) of this length and verifies **directly** by integer dot products
\[
 v_0>0,\qquad A_kv=(e,0,\ldots,0)^{\mathsf T},\qquad
 2^{900}e>Uv_0.
\]
A recurrence suggests the next vector, but its correctness is unnecessary because all these equations and inequalities are checked again. For \(k=0\) the test implies positivity. For larger \(k\) the bottom-right block of \(A_k\) is \(A_{k-1}\) by the Toeplitz pattern. Inductively it is positive definite. The dot products show that its scalar Schur complement is \(e/v_0>0\), proving positive definiteness at the next order. Consequently \(A>0\) and \(T>0\). The displayed pivot margin bounds only the Schur complements.
