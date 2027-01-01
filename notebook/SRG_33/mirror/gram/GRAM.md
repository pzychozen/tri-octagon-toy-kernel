# What a geometric Gram realization would cost

Write \(X(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2\),
\(s(z)=2+3z/(1-z)\), \(C(z)=3(X'/X)(s(z))=\sum c_nz^n\), \(h_0=2c_0\)
and \(h_{\pm n}=c_n\) for \(n>0\). The moments here are real.

**Verdict.** No bounded sequence in a fixed Hilbert space can realize
\(\langle v_i,v_j\rangle=h_{i-j}\) through overlapping three-reading
contrasts. This includes the centered triple \(P(x_n,x_{n+1},x_{n+2})\)
and the middle channel of the comparison \(G=-3P\).
Even without centering, no finite-dimensional space suffices. The finite
form through order 66 is strictly positive. All-order positivity remains open
in this argument.

## The input to the positivity question

Assume the entire order-one completion and its reflection have been established.
If every zero is on the line, put \(\lambda=(\rho+1)/(\rho-2)\) and
\(w=2-\lambda-\lambda^{-1}=9/|\rho-2|^2\). The genus-one logarithmic
derivative, subtracted at \(s=-1\) to cancel the constant, gives
\(h_m=\sum_\rho w\lambda^m\).
Indeed \(3/(s(z)-\rho)=(1-\lambda)(1-z)/(1-\lambda z)\).
At degree zero use \(3[(X'/X)(2)-(X'/X)(-1)]=2c_0\). The subtracted
terms are locally \(O(|\rho|^{-2})\), summable with multiplicities.
This gives positive Toeplitz forms \(T_N=(h_{i-j})_{0\le i,j\le N}\).
Conversely, positivity at every size implies \(|c_m|\le h_0\). The series
then converges in the disk, ruling out a zero to the right by its genuine
logarithmic-derivative pole. Reflection rules out one to the left.

Given all these forms positive semidefinite, take the formal basis indexed
by the integers with this inner product, divide out the null space and
complete. Bilateral translation is unitary, \(v_j=U^jv_0\). This construction
**uses** the unproved assertion. Importing the positive zero weights would
assume the required bound.

## An obstruction from the real radius alone

Assume any Gram realization. Set \(V(r)=\sum_{n\ge0}r^nv_n\), \(0<r<1\).
The fixed diagonal bounds all vectors. Summing the diagonals gives
\[
(1-r^2)\|V(r)\|^2=2C(r)=3\log(1/(1-r))+O(1)\qquad(r\uparrow1).
\]
The Taylor identity extends along this radius by the moment bound and
nonvanishing for real \(s\ge2\). The estimate uses
\(\psi(s/2)=\log(s/2)+O(1/s)\) and \(\zeta'/\zeta(s)\to0\) from absolute
Dirichlet convergence. This argument needs no information about zero locations.

* If \(v_n=\sum_{j=0}^d A_j x_{n+j}\) for fixed bounded linear maps
  with \(\sum A_j=0\), the filter is a finite sum of first differences.
  For bounded \(x_n\) the Abel sums of each difference are bounded by
  \(2\sup\|x_n\|\), by telescoping. This contradicts the display.
* In finite dimension translation on the span of the vectors is an isometry
  by their Gram law. Thus \(C(r)+c_0=\langle (I-rU)^{-1}v_0,v_0\rangle\)
  would be rational, impossible with logarithmic growth.

The bounded-source obstruction requires a **common overlapping sequence**.
It says nothing about arbitrary moving coordinates, nonlinear readouts or
independent triples. The arithmetic index has no demonstrated identification
with a simulation step.

## Sharp growth if a realization exists

For \(S_N=\sum_{j=0}^{N-1}v_j\) and \(q_N=\|S_N\|^2\),
\[
q_N=2\sum_{j=0}^{N-1}(N-j)c_j
   =2N[z^N]\log X(s(z)),\qquad q_N\sim3N\log N.
\]
The equality follows from \(d\log X(s(z))/dz=C(z)/(1-z)^2\).
This is twice the generalized Li coefficient at \(b=1,\sigma=1/2\)
in [Sekatskii's generating function](https://arxiv.org/abs/1411.6209).
The leading term agrees with his [conditional asymptotic](https://arxiv.org/abs/1403.4484).
Related norm interpretations appear in [Lagarias](https://www.numdam.org/item/AIF_2007__57_5_1689_0/)
and [Suzuki](https://doi.org/10.1016/j.jnt.2023.05.007). No priority claim is made.

Here is a direct argument for the asymptotic. In the shift realization,
\(S_N=(I+U+\cdots+U^{N-1})(I-rU)V(r)\), where the polynomial has
coefficient absolute sum \(2+(N-2)(1-r)\). Taking \(r=1-1/N\) for \(N\ge2\)
gives \(q_N=O(N\log(2N))\). Also
\(\sum_{k\ge0}q_kr^k=2rC(r)/(1-r)^2\). The positive measures
\[
\mu_N=\frac{1}{N^2\log N}\sum_{k\ge0}q_k e^{-k/N}\delta_{e^{-k/N}}
\]
have \(m\)-th moments tending to \(3/(m+1)^2\) by setting
\(r=e^{-(m+1)/N}\). These are the moments of \(-3\log y\,dy\) on \([0,1]\).
Polynomial approximation and bounded total masses give weak convergence.
Integrate \(1/y\) over \([e^{-1-\delta},e^{-1}]\) for fixed \(0<\delta<1\).
The limiting measure has no endpoint atoms, so
\[
\frac{1}{\delta N^2\log N}\sum_{N\le k\le(1+\delta)N}q_k
\longrightarrow \frac{3}{\delta}\int_1^{1+\delta}x\,dx.
\]
Stationarity gives \(|\sqrt{q_k}-\sqrt{q_N}|\le\sqrt{q_{k-N}}\) there.
The growth bound makes the displayed average differ from \(q_N/(N\log N)\)
by \(O(\sqrt\delta)+o(1)\). Let \(\delta\downarrow0\).

Two consequences specify the cost in the original variables.

1. For \(v_n=P(x_n,x_{n+1},x_{n+2})\), \(P=I-\mathbf1\mathbf1^\top/3\)
   on a Hilbert direct sum, **\(\|x_N\|^2\sim(3/2)N\log N\)**.
   Indeed \(\|x_{n+1}-x_n\|\le\sqrt{2h_0}\), and summation gives
   \(S_N=P(0,x_N-x_0,x_N+x_{N+1}-x_0-x_1)=(-x_N,0,x_N)+O(1)\).
   The rate is attainable conditional on Gram positivity. Put
   \(A=(4I+U+U^*)/3\ge(2/3)I\), \(x_N=A^{-1/2}S_N\).
   The successive increments are \(A^{-1/2}v_n\).
   The map \(y\mapsto P(0,y,(I+U)y)\) has squared norm
   \((2\|y\|^2+\|(I+U)y\|^2)/3=\langle Ay,y\rangle\).
   Polarization gives the required Gram law.
2. For \(v_n=x_n-2x_{n+1}+x_{n+2}\),
   **\(\|x_N\|^2\sim N^3\log N\)**. Double summation gives
   \(x_N=x_0+N(x_1-x_0)+\sum_{k=1}^{N-1}S_k\).
   Since \(2\langle S_i,S_j\rangle=q_i+q_j-q_{|i-j|}\), the squared
   norm of that sum divided by \(N^3\log N\) tends to
   \(3\int_0^1\int_0^1\min(u,v)\,du\,dv=1\) by bounded convergence
   of the corresponding step functions. The affine part is lower order.

## The finite recursion

Start at \(v_0^{\rm pred}=h_0\). Write \(v\) for the current residual variance
and \(a_j\) for the predictor coefficients. At lag \(n\), eliminate indices
\(1,\dots,n-1\) from the enlarged block, assuming the preceding block is
strictly positive. The endpoint Schur matrix is
\[
\begin{pmatrix}v & h_n-p\\ h_n-p & v\end{pmatrix},
\qquad p=\sum_{j=1}^{n-1}a_jh_{n-j}.
\]
Reversal gives equal diagonal entries and reversed predictors at opposite
ends. Subtracting \(r_n=(h_n-p)/v\) times the far residual from the near one
gives \(a'_j=a_j-r_n a_{n-j}\), \(a'_n=r_n\), \(v'=v(1-r_n^2)\).
The new block is positive definite exactly in the open interval
\((p-v,p+v)\). At either endpoint it is singular positive semidefinite.
The next division by zero is invalid. A positive definite prefix alone
admits arbitrary strictly interior choices at each later step.

The [integer replay](gram_bounds.py) uses the original dyadic enclosures
through lag 64. The last row requires one more Taylor coefficient.

| Test | Certified result |
|---|---|
| \(X\) through lag 64 | All scalar and reflection inequalities strict |
| \(r_{64}\) | \([-0.999786699656,-0.999786699655]\) |
| Radius \(v_{64}^{\rm pred}\) of the admissible lag-65 interval | \([4.003902855513,4.003902855514]\cdot10^{-185}\) |
| \(r_{65}\) with the extra Taylor coefficient | \([0.999784552163,0.999784552164]\) |

Thus the **order-66** form is positive definite with the extra calculation.
The initial data alone only predict a narrow interval. They also force a
finite geometric cost. The 65-term sum has squared norm \(>591.3575\) and
the sum weighted by \(1,2,\ldots,33,32,\ldots,1\) has squared norm \(>207486.83\).
For projected windows the first is at most \(8B^2\) with
\(B=\max_{0\le j\le66}\|x_j\|\), since the sum is \(P(0,a,a+b)\) with
\(\|a\|,\|b\|\le2B\). For middle comparisons the second equals
\(\|x_{66}-2x_{33}+x_0\|^2\le16B^2\). Hence \(B>8.59\) and \(B>113.87\)
in the respective models.

## Controls

For \(H_a(w)=2a+16^w+16^{-w}\), use \(w=s-1/2\).
Products add their logarithmic-derivative moments.

| Input | First scalar failure | First negative Schur complement | Reflection at stop |
|---|---:|---:|---:|
| \(H_{3/4}\) | none to 24 | none to 24 | \(-0.985057685996\) |
| \(XH_{3/4}\) | none to 24 | none to 24 | \(-0.985394061153\) |
| \(H_{3/2}\) | 5 | 3 | \(1.227788067904\) |
| \(XH_{3/2}\) | 5 | 3 | \(1.212133244230\) |

The last column gives lower endpoints within \(10^{-12}\). At lag 3
the matrix has four rows. In fact \(H_{3/4}\) is positive at all orders
by its order-one factorization and infinitely many distinct line zeros.

**A delayed failure with the exact same prefix.** Multiply \(X\) by
\[
1+\frac{10^{-184}}{66}
\left(\frac{(s-2)(s+1)}9\right)^{66}.
\]
This preserves reflection, order one and signs on the real axis. The inner
factor becomes \(z/(1-z)^2\). Hence the first change to \(C\) is
\(+10^{-184}z^{65}\), more than the entire allowed width. The modified
function first fails the Gram test at lag 65 and still passes the scalar
test there. This polynomial can introduce zeros outside the strip and
changes the arithmetic function. The earlier exact-prefix construction
preserves the strip but does not prescribe the first failing order.

## Replaying and auditing the bounds

Use Python 3.10 or later with the classical certificate's enclosures.json.
The optional extension requires the accompanying trusted certify.py.

~~~text
python -B gram_bounds.py path/to/enclosures.json
python -B gram_bounds.py path/to/enclosures.json --extend
~~~

The extension recomputes the series in memory at degree 65 using the same
eta tail bound \(2^{k-1080}\) through degree 66. It checks the preceding
928-bit rounded prefix before testing the new lag. No previous file changes.

For the controls put \(L=8\operatorname{atanh}(1/3)=\log16\),
\(y=L(s-2)\). Then \(3H'_a/H_a=3L R(y)\), where
\[
R(y)=\frac{4096e^{2y}-1}{4096e^{2y}+128a e^y+1}.
\]
Exact rational derivatives follow by differentiating the denominator times
\(R\). The positive log series after \(J=310\) terms has remainder at most
\(9/3^{2J+1}\). Enclose powers by directed dyadic rounding, then compose
with \(s-2=3z/(1-z)\) by binomial coefficients.

All moment intervals use integer units \(2^{-928}\). A matrix of lower
endpoints plus or minus \(D I\), with \(D\) the maximum interval width
times one more than the number of moments, brackets the true matrix in
quadratic form order by Cauchy–Schwarz. At an unspecified next lag use the
same free value on both sides. Eliminating the interior preserves this
order by minimization. Thus both \(v+p\) and \(v-p\) are bracketed by the
comparison matrices, giving directed bounds on the admissible endpoints
and on each reflection coefficient. For every preceding comparison block
\(A\), integer vectors are checked directly against
\(Aq=(e,0,\ldots,0)^\top\) with \(q_0,e>0\).
Induction on the trailing block gives positivity, \(v=e/q_0\) in integer
units and \(a_j=-q_j/q_0\). The recurrence proposing the vectors need
not be trusted. This is a finite integer certificate, separate from the
conditional infinite argument.
