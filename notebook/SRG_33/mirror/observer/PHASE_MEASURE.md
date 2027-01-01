# A necessary phase distribution for shift models

Let $X(s)=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)$ and expand about zero

$$
C(z)=3\frac{X'}{X}\left(\frac{2+z}{1-z}\right)=\sum_{n\ge0}c_n z^n,\qquad
h_0=2c_0,\qquad h_n=c_n\quad(n>0).
$$

**Test.** Suppose a finite positive measure $\mu$ on the circle has moments $h_n=\int e^{in\theta}\,d\mu(\theta)$ for every $n\ge0$, using $-\pi<\theta\le\pi$. Its total mass is $h_0$. Then

$$
\boxed{\displaystyle
\mu\{|\theta|\le\delta\}\ \sim\ \frac{3}{\pi}\delta\log(1/\delta)
\quad(\delta\downarrow0).}
$$

The phase $0$ represents the point $1$ on the moment circle. There can be no atom there and no gap around it. A locally bounded density with respect to angle also fails. The test permits arbitrarily fine discrete accumulation. It is conditional on a representation and gives no proof that one exists.

## From the positive real axis to a shrinking arc

Moment boundedness gives convergence in the open disk. The series agrees with $C(r)$ for $0\le r<1$ by analytic continuation along the real segment, since the argument $s=(2+r)/(1-r)\ge2$ stays in the Euler product region. As $s\to+\infty$,

$$
\frac{X'}{X}(s)=\frac1s+\frac1{s-1}-\frac{\log\pi}{2}
 +\frac12\frac{\Gamma'}{\Gamma}(s/2)+\frac{\zeta'}{\zeta}(s)
=\tfrac12\log(s/(2\pi))+o(1).
$$

Use the [digamma asymptotic](https://dlmf.nist.gov/5.11.E2) and absolute convergence of the differentiated Dirichlet series at $s\ge2$. Therefore $2C(r)\sim3\log(1/(1-r))$. The factor two in $h_0$ gives the exact Poisson integral

$$
\int\frac{1-r^2}{(1-r)^2+rt^2}\,d\mu=2C(r),
\qquad t=2|\sin(\theta/2)|.
$$

Indeed the kernel is $1+2\sum_{n\ge1}r^n\cos(n\theta)$ and the moments are real. Set $q=(1-r)/\sqrt r$. Then

$$
G(q)=\int\frac{d\mu}{q^2+t^2}
 =\frac{r}{1-r^2}\,2C(r)
 \sim\frac{3}{2q}\log(1/q).
$$

The remaining step recovers the mass on shrinking arcs from this average. Weight $\mu$ by $1/[G(q)(q^2+t^2)]$ and push this probability to $u=q^2/(q^2+t^2)\in[0,1]$, obtaining $\nu_q$. For every $b>0$,

$$
\int\frac{d\nu_q(u)}{1+(b^2-1)u}=\frac{G(bq)}{G(q)}\longrightarrow\frac1b.
$$

Every weak subsequential limit has these integrals. They determine all polynomial moments by expanding for $|b^2-1|<1$, hence the measure by polynomial density. The law $u=\cos^2 v$ with $v$ uniform on $[0,\pi/2]$ has precisely these integrals by substituting $\tan v$. Compactness gives convergence to this law. The bounded test function $\mathbf1_{[1/2,1]}(u)/u$, defined as zero near zero, has just one discontinuity of limiting mass zero. Thus

$$
\frac{\mu\{t\le q\}}{q^2G(q)}
=\int_{[1/2,1]}\frac{d\nu_q(u)}u
\longrightarrow \frac{2}{\pi}\int_0^{\pi/4}\sec^2 v\,dv=\frac2\pi.
$$

Putting $q=2\sin(\delta/2)\sim\delta$ proves the displayed constant. This is a special application of classical Stieltjes transform asymptotics. See [Langer and Woracek, Appendix A](https://doi.org/10.1017/prm.2023.128) for general background.

## Application to the geometry

For the [two torus fields](OBSERVER.md) take $v=f_j/24$ in ordinary Euclidean grid norm and $U$ the cyclic left shift by one column. Direct orthogonality gives
$\langle U^nv,v\rangle=2+\tfrac92\cos(n\pi/3)$
for either start. Its measure has mass $2$ at phase zero and $9/4$ at each of $\pm\pi/3$. The Gram matrix has rank at most three. No nonzero rescaling repairs the atom at zero. Any order-24 shift has only finitely many phases and repeats its first vector by step 24.

More generally any finite-dimensional linear iterate has a rational moment generating function by the matrix resolvent. The logarithmic divergence of $C(r)+c_0$ excludes such a realization even without positivity. For infinite models, changing the state to $U^jv$ for an isometry leaves all its shift correlations unchanged. Replacing $U$ by $e^{i\phi}U$ instead rotates the moment measure and changes each moment by a phase (inner product linear in its first slot). The required concentration concerns the original phase origin.

**Limit of the test.** Multiplying $X(s)$ by $2a+2\cosh((s-1/2)\log16)$ for either positive test value adds only a bounded term to its logarithmic derivative as $s\to+\infty$. Even the off-axis control passes this leading real-axis growth check. Any positive measure for that control would have to obey the same arc law, but the off-axis zero with $\Re s>1/2$ produces a pole of the logarithmic derivative at $z=(s-2)/(s+1)$ with $|z|<1$, contradicting bounded moments. The estimate tests proposed models without deciding positivity.
