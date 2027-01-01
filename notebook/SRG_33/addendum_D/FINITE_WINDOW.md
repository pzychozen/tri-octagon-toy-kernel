# A finite upper limit on agreement with the fixed tail

Write $X(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2$, and use the **raw** coefficients $h_0/2+\sum_{n\ge1}h_n z^n=3(X'/X)((2+z)/(1-z))$. For $j\ge32768$ put $\gamma_j=2\pi j/\log j$. D assigns this channel mass $18/(\gamma_j^2+9/4)$ and cosine $(\gamma_j^2-9/4)/(\gamma_j^2+9/4)$. Denote the sum of its cosine moments over these indices by $d_n$.

**Finite obstruction.** If $(a_{|i-j|}-d_{|i-j|})_{0\le i,j<60000}$ is positive semidefinite, then

$$
\max_{0\le n<60000}(a_n-h_n)> 4.6\cdot 10^{-6}.
$$

This excludes any positive completion retaining the specified raw tail. It bounds how long agreement can persist. It does not locate the first error or constrain a freely rescaled tail. The argument uses an existing verification of zeros to finite height, with no hypothesis about the zeros above that height.

## The finite test

Set $x=42000$, $r=(x-3/2)/(x+3/2)=27999/28001$, $M=60000$ and $e=7/500$. Form

$$
W(a)=(1-r^2)\sum_{0\le i,j<M} r^{i+j} a_{|i-j|}.
$$

The weights are nonnegative with sum less than $(1+r)/(1-r)=28000$. By hypothesis $W(a)\ge W(d)$. For any nonzero $\lambda$ and a sequence $a_n=w(\lambda^n+\lambda^{-n})/2$, the two geometric sums give

$$
W(a)=\frac{w(1-r^2)}{(1-r\lambda)(1-r/\lambda)}
  [1-(r\lambda)^M][1-(r/\lambda)^M].
$$

For a genuine cosine the last product is at least $(1-r^M)^2$. Substituting $w=18/(t^2+9/4)$ and $(\lambda+\lambda^{-1})/2=(t^2-9/4)/(t^2+9/4)$ gives $12x/(x^2+t^2)$ for the fraction preceding the brackets.

## Lower bound from a finite part of the tail

The [integer certificate](finite_window.py) proves

$$
2x\sum_{32768\le j<2^{30}} \frac{1}{x^2+\gamma_j^2}>4.69.
$$

It partitions each dyadic interval into 1,024 equal pieces. In each piece $[a,b)$ replace every numerator $2\pi j$ in the ordinate by $(44/7)b$, and every logarithm in the denominator by a lower bound at $a$. Use the first seven positive terms of the series for $2\operatorname{atanh}((v-1)/(v+1))$ to bound $\log v$ for $1\le v\le2$, after extracting powers of two. Machin's formula with alternating remainders gives $3.14<\pi<22/7$. The code rounds each block's contribution down to units of $10^{-20}$. The resulting lower bound is 4.69936924197517660457. The omitted terms are positive. Hence $W(d)>6(1-e)^2\,4.69$ once $r^M<e$.

## Upper bound for the arithmetic test

Use the [Hadamard product](https://dlmf.nist.gov/25.2.E12) and [reflection](https://dlmf.nist.gov/25.4). Pair the zeros as $\rho=1/2+it$ and $1-\rho$, once per pair with multiplicities. Here $t$ may be complex. The function is even about the centre and nonzero there. The paired product in $x=s-1/2$ has factors $1+x^2/t^2$ with $\sum |t|^{-2}<\infty$. Evenness removes the possible linear exponential. Thus $X'/X$ is a locally normally convergent sum of $2x/(x^2+t^2)$ away from poles. Extracting any finite number of coefficients near $z=0$ is legitimate.

With $\lambda=(\rho+1)/(\rho-2)$ the paired raw coefficients have exactly the form used above, even for complex $t$. Set $B_t=12x/(x^2+t^2)$. Their window is $B_t[1-(r\lambda)^M][1-(r/\lambda)^M]$, and $\sum B_t=6(X'/X)(1/2+x)$.

We use only the first 10,000 units of height from [Platt and Trudgian's finite verification](https://arxiv.org/abs/2004.09765). Up to that height $|\lambda|=1$. For $|\Im\rho|\ge10000$ both $|\lambda|^2$ and $|\lambda|^{-2}$ are at most $1+3/10^8$ since the real part of $\rho$ lies in $[0,1]$ and the squared numerator and denominator differ by at most three. Consequently both $r|\lambda|$ and $r/|\lambda|$ are at most $1-1/14010$. The binomial lower bound for $(1+1/14010)^M$ exceeds $500/7$. Both $M$-th powers are therefore below $e$, as is $r^M$.

If $t=\tau+i\nu$ with $|\nu|\le1/2$, then $\Re B_t>0$ and

$$
\frac{|\Im B_t|}{\Re B_t}\le\frac{|\tau|}{x^2+\tau^2-1/4}
\le\frac1{2\sqrt{x^2-1/4}},\qquad |B_t|\le1.001\Re B_t.
$$

Taking real parts introduces a factor no larger than $1+1.001(2e+e^2)<1.029$. For $s=x+1/2$ use $\zeta'/\zeta(s)<0$ from the absolutely convergent series and $\psi(y)<\log y$ for $y>0$. The latter follows from strict Jensen applied to the logarithm of a gamma variable of shape $y$ and unit scale. This gives

$$
(X'/X)(s)<1/s+1/(s-1)+\tfrac12\log(s/(2\pi))<4.41 .
$$

The certificate uses the first 50 terms of the exponential series to check $\log(s/6.28)<8.81$. Thus $W(h)<6\cdot1.029\cdot4.41$. Subtraction gives $W(a)-W(h)>0.13025544$, larger than $28000\cdot 4.6\cdot10^{-6}$. This proves the claim.

## What this says about the fitted matrices

No fitted compression retaining this tail and exact through lag $2N-1$ can stay positive at $N\ge30000$. This is an upper bound, not an estimate of the first failed pivot. A stronger matrix statement follows without calculating a large determinant.

Write $M=2N$ with $N=30000$. Multiply $\sum_{j<M}r^j e^{ij\theta}$ by $e^{-i(N-1/2)\theta}$, which does not change its squared modulus. Pair opposite half-integer frequencies. Its real and imaginary parts are $\cos(\theta/2)P(\cos\theta)$ and $\sin(\theta/2)Q(\cos\theta)$ with polynomials of degree at most $N-1$ by the cosine and sine recurrences. Put $\cos\theta=1-2\alpha b$, $\alpha=9/400$, and let $p,q$ be their coefficient vectors after substitution. For D's residual moment matrices $A,B$ at the fitted anchor the coefficientwise Chebyshev identity yields

$$
\frac{W(h)-W(d)}{18(1-r^2)}
 =p^\top(A-\alpha B)p+\alpha q^\top Bq<0.
$$

As $A-\alpha B=(A-B)+(1-\alpha)B$, at least one of $B$ and $A-B$ has a negative quadratic direction. Zero padding retains that direction at every larger size. These are the **tail-subtracted** matrices. No negativity of the original arithmetic Gram matrix follows.

## Verification scope

[Lean](../../../lean/TriOctagon/SRGDWindow.lean) checks the finite kernel multiplier, the power slack, finite coefficient budget, the implication from window bounds with a positive Gram remainder, prefix failure and the final scalar sign split. The paired product, external zero verification, polynomial representation and analytic bounds above are written inputs. The rational script independently certifies the numerical inequalities. The exploratory GPU run supplied the scale and is unnecessary for the proof.
