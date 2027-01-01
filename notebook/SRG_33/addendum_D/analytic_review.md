# How an infinite tail fails, even after correcting its growth

**Independent mathematical review of Addendum D.** The finite interpolation arguments survive. Two further tests address the proposed infinite extension. The first uses a single frequency. The second describes which terms a smooth counting law would need. Neither assumes a location for the zeros of the completed function.

## What the matrix computation establishes

The Schur pivot in D has a direct meaning. With $A=(p_{i+j})$, $B=(p_{i+j+1})$, $T=A^{-1}B$ and $v=(p_N,\ldots,p_{2N-1})^\top$, the first $N-1$ columns of $T$ shift the basis and $AT^Ne_0=v$. Self-adjointness in the $A$ metric gives the first $2N$ moments. At degree $2N$ the missing moment is exactly $p_{2N}-v^\top A^{-1}v$. Multiplying by the leading coefficient of $18T_{2N}(1-2\alpha b)$ gives the stated raw error $9(4\alpha)^{2N}S_N$. The positivity checks on $A$, $B$ and $A-B$ put the finite spectrum in $(0,1)$. The positive next pivot certifies a strict deficit for that size.

Agreement at the second anchor through $2N-1$ is interpolation by design. At the first anchor, agreement within the archived 65 intervals has a different explanation. The test uses a high-order approximation of the same arithmetic function. The certificate, the numerical evaluation and the general algebra are distinct checks. At neither anchor is positivity at every order a consequence of the finite pivots.

## One frequency can settle a proposed model

Put $a=9/4$, $s=1/2+x$ and $z=(x-3/2)/(x+3/2)$. Write $D(x)$ for the modeled logarithmic derivative, so that $3D(x)=h_0/2+\sum_{n\ge1}h_n z^n$. A cosine of raw weight $w>0$ and phase with cosine $c<1$ contributes

$$
\frac{w}{6}\frac{1-z^2}{1-2cz+z^2}
=\frac{wx}{2(1-c)(x^2+\gamma^2)},\qquad
\gamma^2=a\frac{1+c}{1-c}.
$$

For D's canonical weight $w=18/(\gamma^2+a)$ this is $2x/(x^2+\gamma^2)$. It equals $1/(x-i\gamma)+1/(x+i\gamma)$. An arbitrary positive weight multiplies this pair by $\lambda=w(\gamma^2+a)/18$. Every term has nonnegative real part on $\Re x>0$. This remains true for an additional finite positive phase measure by integration of the Poisson kernel. A zero-angle mass contributes $wx/9$ there.

Suppose every lag matched. The two analytic functions would agree near $x=3/2$. The model is analytic throughout the right half-plane since its total correlation mass is finite. The meromorphic identity theorem therefore gives $D(x)=X'(1/2+x)/X(1/2+x)$ there. For normalized agreement the equality is up to a fixed positive scalar. At $x=\varepsilon+i\gamma$ the chosen channel alone contributes real part at least $\lambda/\varepsilon$. The arithmetic side stays bounded as $\varepsilon\downarrow0$ unless $X(1/2+i\gamma)=0$.

**Therefore any single positive channel at a certified nonzero ordinate rules out exact agreement, even if all other positive channels are free.** No finite or infinite positive addition can cancel this divergence. The test concerns a fixed positive contribution. Changing the frequency or removing the channel changes the model.

The [small Arb check](atom_test.py) uses Python with python-flint 0.9.0, 256 and 384 bits and no table of zeros. Run **python -B atom_test.py**. It encloses the first ordinate with $J=32768$ and evaluates $\zeta$ over the enclosing ball. Each implicit root is bracketed on its increasing branch by directed bisection. Define $\Phi(t)=\frac{t}{2\pi}(\log(t/(2\pi))-1)$.

| First ordinate or defining equation | Approximate ordinate | Approximate modulus of zeta |
|---|---:|---:|
| $2\pi J/\log J$ | 19802.183617 | 0.702362 |
| $J=\Phi(t)$ | 27836.781333 | 0.700972 |
| $J=\Phi(t)+11/8$ | 27835.752373 | 1.017958 |
| Also include $1/(48\pi t)$ | 27835.752372 | 1.017955 |
| Also include $7/(5760\pi t^3)$ | 27835.752372 | 1.017955 |

In each case the [directed lower bound](atom_test.txt) is strictly above 0.7. Rounding hides the tiny difference between the last two ordinates. This separate computer-assisted result already excludes all five specific positive tails.

## The original growth law, with its constant

For a canonical tail let $N(t)$ count its positive ordinates up to $t$. Stieltjes integration by parts gives

$$
D(x)=\int_0^\infty K_x(t) N(t)\,dt,\qquad K_x(t)=\frac{4xt}{(x^2+t^2)^2},\qquad x>0 .
$$

For $\gamma_j=2\pi j/\log j$ and $j\ge J$, inversion gives
$N(t)=\frac{t}{2\pi}[\log(t/(2\pi))+\log\log t+o(1)]$
as $t\to\infty$. Flooring and the fixed initial index change the count by a bounded amount. With $u=t/x$ the relevant weight is $u^2/(1+u^2)^2$. Its integral and its integral against $\log u$ both equal $\pi/4$. For the latter, average the integral with its image under $u\mapsto1/u$, then integrate by parts using $(u^2-1)/(1+u^2)^2=-(u/(1+u^2))'$. The term $\log\log(xu)-\log\log x$ tends to zero under the integral. On $x^{-1/2}\le u\le x^{1/2}$ this follows by bounded convergence. Outside that interval the power tails dominate even the extra logarithms, with the counting estimate used only for $t$ above a fixed threshold. Consequently

$$
D(x)=\tfrac12\log(x/(2\pi))+\tfrac12\log\log x+\tfrac12+o(1).
$$

Thus the excess over the target grows as $\tfrac12\log\log x+\tfrac12+o(1)$. This is stronger than the bounded-remainder version in D. A finite head of positive nonzero frequencies contributes only $O(1/x)$.

## Why a finite list of smooth corrections still fails

Consider a new canonical tail. For all sufficiently large integers $j$ take the increasing-branch solutions of

$$
j=A(t),\qquad A(t)=\Phi(t)+\beta+\sum_{r=1}^q c_r t^{1-2r}
$$

for fixed $q$ and real constants. Allow any fixed finite head of rotations with positive weights and nonzero phases. If this model agreed at all lags, then for **every** $r\ge1$ it would have to satisfy

$$
c_r=\frac{(1-2^{1-2r})\,|B_{2r}|}{4r(2r-1)\pi},
$$

where $B_{2r}$ are Bernoulli numbers and omitted coefficients are zero. All right sides are positive. Thus **no finite truncation of this form works**, irrespective of the head or index shift. This concerns a particular smooth family with canonical weights, not general positive representations. The formal infinite list is an asymptotic requirement. It supplies neither a convergent solution nor individual zero locations.

**Arithmetic side.** The exact expression for the target is

$$
\frac1{x+1/2}+\frac1{x-1/2}-\frac12\log\pi+
\frac12\psi(x/2+1/4)+\frac{\zeta'}{\zeta}(x+1/2).
$$

The last term is exponentially small along the positive real axis by absolute convergence. The rational terms contain only odd inverse powers. Expanding the [digamma asymptotic](https://dlmf.nist.gov/5.11.E2) at $x/2+1/4$ yields the leading term $\tfrac12\log(x/(2\pi))$, the coefficient $7/4$ at $x^{-1}$ and the following coefficient at $x^{-2r}$,

$$
-\frac{2^{2r-1}}{2r}B_{2r}(1/4)
=\frac{(1-2^{1-2r})B_{2r}}{4r}.
$$

The identity follows from the generating function $t e^{yt}/(e^t-1)$ by duplication and reflection. The signs follow directly by writing $f(t)=(t/2)\coth(t/2)=1+\sum_{r\ge1} a_r t^{2r}$, where $a_r=B_{2r}/(2r)!$. The equation $tf'=f-f^2+t^2/4$ gives $a_1=1/12$ and $(2r+1)a_r=-\sum_{i=1}^{r-1}a_i a_{r-i}$ for $r>1$. Induction gives alternating nonzero signs. In particular the first two even coefficients of the target are $1/48$ and $-7/1920$.

**Smooth terms.** Above a fixed sufficiently large $T$, the counting staircase equals

$$
N(t)=\Phi(t)+\beta-J+\tfrac12+\sum_{r=1}^q c_r t^{1-2r}
       +\left(\tfrac12-\{A(t)\}\right)
$$

if the integer labels begin at $J$. Below $T$, any bounded change in the count contributes only odd inverse powers starting at $x^{-3}$ by expansion of $K_x$ on that compact interval. Integrating $\Phi$ on the entire positive axis gives exactly $\tfrac12\log(x/(2\pi))$ by the two integrals above. A constant integrates to twice that constant divided by $x$. A correction $c_r t^{1-2r}$ on $[T,\infty)$ contributes

$$
4c_r x^{-2r} I_r(T/x),\qquad I_r(b)=\int_b^\infty\frac{u^{2-2r}}{(1+u^2)^2}\,du .
$$

The constant term of $I_r(b)$ at $b=0$ is $(-1)^{r+1}(2r-1)\pi/4$. Indeed $I_1(0)=\pi/4$ and $I_r+I_{r+1}=J_r$ with $J_r(b)=\int_b^\infty u^{-2r}/(1+u^2)\,du$. Use $J_0(0)=\pi/2$ and $J_r=b^{1-2r}/(2r-1)-J_{r-1}$ for $r\ge1$. All nonconstant powers are odd. A finite head contributes a sum of rational functions $2\lambda x/(x^2+\gamma^2)$, again with only odd inverse powers.

**Staircase remainder.** For completeness the centered sawtooth contributes no even powers to any finite order. Fix $R\ge1$ and put $m=2R-1$. The period-one function $\tfrac12-\{t\}$ has mean zero. Take successive periodic primitives, subtracting each primitive's mean. Each is bounded. Integrate by parts $m$ times on $[T,\infty)$, dividing by $A'(t)$ at each step. The primitives are locally absolutely continuous, so jump values of the original sawtooth have no effect. All boundary terms at infinity vanish. Those at $T$ have only odd inverse powers. The remaining integral has a bounded periodic factor evaluated at $A(t)$, multiplying

$$
\sum_{j=0}^m b_j(t)\,\partial_t^j K_x(t),
\qquad b_j(t)=O(t^{j-m}(\log t)^{-m}).
$$

This follows by the product rule since the $i$-th derivative of $1/A'(t)$ is $O(t^{-i}/\log t)$ for $t\ge T$. Subtract the Taylor polynomial of $K_x$ in $t$ through degree $m-1$, which has only odd degrees through $m-2$ and is zero if $m=1$. Its differentiated terms against these coefficients are integrable at infinity and supply only odd inverse powers of $x$. For $T\le t\le x$, the $j$-th derivative of the remainder is $O(x^{-m-2}t^{m-j})$ by scaling $K_x(t)=x^{-2}K_1(t/x)$. For $t\ge x$ it is $O(x^{-m}t^{m-2-j})$ by the polynomial degree and kernel decay. After multiplication by $b_j$ and integration both bounds are $o(x^{-m-1})=o(x^{-2R})$. This proves the assertion.

Comparing the even coefficients now forces the stated list. At the first odd order, if the head consists of $J-1$ canonical channels, its contribution is $2(J-1)/x$. Thus $2(\beta-J+1/2)+2(J-1)=7/4$, requiring $\beta=11/8$. This is the midpoint shift for integer labels. Different head weights change this condition. The common leading logarithm fixes the overall scale even when only normalized correlations are compared.

## What a larger scan can test

With arbitrary fixed weights the relevant cumulative quantity is $\sum_{\gamma_j\le t}\lambda_j$, not simply the number of channels. A smooth density alone cannot distinguish a change in spacing from a change in weight. A large parallel scan can compare residuals or propose phase laws. The local test at a single proposed atom is cheaper and excludes these particular models without searching a large range. Neither the analytic expansions nor the directed zeta evaluations are Lean results.
