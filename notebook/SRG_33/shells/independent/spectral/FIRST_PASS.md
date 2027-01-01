# A three-reading test from a germ of the completed function

## Inputs and scope

* TriOcta Lab at fe5d234c552d32a30a6b8e621f8110c0afc34990, notebook/SRG_33/height/three_starts.tex, equations (1)–(3), height/addendum.tex on the distance and registration of the marks, constants/constants.tex on the additional assumptions needed for a cubic trace. The relevant Lean sources are TriOctagon/SRGContrast.lean (g, contrasts, projection), SRGShared.lean (Shared and shared_iff_radii) and SRGFirstMarks.lean (marks_iff and radius_position).
* A Ψ-Spectral Recursive Operator System for Emergent Structure, 20 January 2026, pp. 2–3 §§1.1–1.6, SHA-256 7dce9e1dbb9f6716af8454e1df76ea524caf12f757ce7777d6890d28c6ff3bce. I checked the displayed formulas on the rendered pages.
* OpenAI, [The arithmetic tensor curve VII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VII/paper.tex), 30 December 2026, TeX blob 27c8e97a09d198a0f6e877bd590ff0ece7bbee5a, lines 132–142 and 174–216. Theorem 1.1 targets all zeros of the completed standard function for any number field and unitary cuspidal representation of GL(n). It also includes a cohomological multiplicity identity and a statement about poles. Theorem 1.2 targets temperedness at **every** place. I use neither theorem as a premise. My global test concerns the location assertion only and requires the usual analytic input specified below.

The established SRG comparison is \(G=-3P\), with \(P=I-\mathbf1\mathbf1^*/3\). It kills a common reading. Shared height still requires \(ab=cd=h^2\) for two admissible ordered pairs with different sums. At height 33 and step eight the ordered marks are \((9,121),(33,33),(121,9)\). The assignment of **successive coefficients** to these channels is a new experimental choice. The circle data supply no arithmetic time evolution.

For a normalized multiplicative Hecke sequence with \(a(p^2)=a(p)^2-1\), writing \(x=a(3),y=a(11)\), the products of readings on the marks give
\[
 ((x^2-1)(y^2-1),\ x^2y^2,\ (x^2-1)(y^2-1)).
\]
The outer-minus-middle contrast is \(1-x^2-y^2\). Hence zero contrast would restrict both real traces here. Every experiment using only integers supported on 3 and 11 still misses a free prime in the abstract Hecke recurrence. Set \(x=y=1/\sqrt{2}\), giving three equal products \(1/4\), and take \(a(5)=0\) in one model and \(5/2\) in another. Extend both by \(a(p^{k+1})=a(p)a(p^k)-a(p^{k-1})\) and multiplicativity, with the same other traces and \(a(1)=1\). The two characteristic pairs at 5 are \(\{\pm i\}\) and \(\{2,1/2\}\). The second grows exponentially. These are formal models and make no claim to cuspidal realization. The classical discriminant normalization would be \(a(p)=\tau(p)p^{-11/2}\).

## The germ and the exact middle channel

Let \(X\) be the entire completion after exactly removing known poles with their multiplicities. In the classical case take
\[
 X(s)=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s).
\]
For a general target use \(Q^{s/2}G_\pi(s)L_\pi(s)\) with its own archimedean data and exact pole corrections. Assume independently of the desired zero statement that \(X\) is nonzero as a function, entire, has zeros symmetric under \(\rho\mapsto1-\bar\rho\), and is nonzero at a real \(\alpha>1\) chosen inside the domain of absolute Dirichlet convergence. For the global uniform constant below also assume the genus-at-most-one logarithmic derivative expansion. This holds in particular under the usual order-one factorization, with a zero at the origin separated if needed. The radius argument alone needs no product formula.

Put \(D=2\alpha-1\), \(s(z)=\alpha+D z/(1-z)\). Then
\(\Re s(z)-1/2=D(1-|z|^2)/(2|1-z|^2)\).
Define coefficients at zero by
\[
 H(z)=\frac{d}{dz}\log X(s(z))=\sum_{m\ge0}h_mz^m,\qquad
 C(z)=(1-z)^2 H(z)=D\frac{X'}{X}(s(z))=\sum_{m\ge0}c_mz^m.
\]
No zero ordinates are needed. Derivatives of the original Dirichlet series at \(\alpha\) have weights \((-\log n)^j n^{-\alpha}\) on its coefficients, and the pole, conductor and gamma factors are explicit. If \(f_j=[u^j](X'/X)(\alpha+u)\), then \(c_0=D f_0\) and \(c_m=D\sum_{j=1}^m {m-1\choose j-1}D^j f_j\) for \(m>0\).

**Derived identity.** Taking \(h_{-1}=h_{-2}=0\), the middle output of the actual SRG comparison of \((h_{m-2},h_{m-1},h_m)\) is exactly \(c_m\). In particular it removes the double conformal derivative factor. Treat real and imaginary parts separately when using the real operator.

**Pole test.** Each zero \(\rho\) on the right produces a pole at
\(r=(\rho-\alpha)/(\rho+\alpha-1)\), strictly inside the disk. Its residue in \(H\) is the multiplicity. The factor \((1-r)^2\) in \(C\) is nonzero. Distinct zeros give distinct poles and coincident zeros add. Conversely these are the only possible singularities in the disk. Consequently all zeros are on the line if and only if
\[
 \limsup_{m\to\infty}|c_m|^{1/m}\le1 .
\]
The left half follows by reflection. If the condition fails, the limsup is the largest \(|1/r|\) of the offending zeros. A pole nearest zero always exists when there is any interior pole, by discreteness and compactness of smaller closed disks.

## A stronger, explicit constant and a positivity test

Define
\[
 M = D\big[(X'/X)(\alpha)-(X'/X)(1-\alpha)\big].
\]
The ordinary conjugate functional equation \(X(s)=\omega\overline{X(1-\bar s)}\), with constant \(\omega\), gives \(M=2\Re c_0\). Without this equation retain the two-point definition. The uniform bound uses this extra input only to compute M from one germ.

For a zero with multiplicity repeated in sums set \(\lambda=(\rho+\alpha-1)/(\rho-\alpha)\), \(w=2-\lambda-\lambda^{-1}\). In the logarithmic derivative expansion the unknown constant cancels on subtraction. The elementary term is
\[
 \frac D{s(z)-\rho}=(1-\lambda)\frac{1-z}{1-\lambda z}.
\]
Subtracting the value at \(1-\alpha\) from the value at \(\alpha\) gives \(w\). The coefficient for \(m\ge1\) is \(w\lambda^m\). Hence
\[
 M=\sum_\rho w_\rho,\qquad c_m=\sum_\rho w_\rho\lambda_\rho^m\quad(m\ge1).
\]
This calculation uses locally normal convergence of the subtracted expansion. Indeed the difference terms are \(O(|\rho|^{-2})\) on compact sets avoiding zeros, and the inverse squares are summable. The same holds at any fixed coefficient order. There is no invalid absolutely convergent claim about unweighted sums of unit phases.

On the line, \(|\lambda|=1\) and \(w=|1-\lambda|^2\). **All zeros on the line are equivalent to the single family \(|c_m|\le M\) for all \(m\ge1\)** under the stated hypotheses. Necessity follows by positivity and sufficiency by the pole test. An alternative is positivity of every Toeplitz matrix \([b_{j-k}]_{j,k=0}^N\) with \(b_0=M,b_m=c_m\) for \(m>0\) and \(b_{-m}=\bar c_m\). Necessity is the integrated squared modulus of a polynomial against \(\sum w\delta_\lambda\). The minors on indices 0 and \(m\) suffice for the converse. The zeroth moment here is **M**, generally different from \(c_0\).

## Spread, cancellations and an exact uniform threshold

A second measurement applies \(P=-G/3\) to \(v_m=(c_m,c_{m+1},c_{m+2})\) for \(m\ge1\). Define
\[
 E_m=\|P v_m\|^2=\tfrac13\sum_{i<j}|c_{m+i}-c_{m+j}|^2.
\]
On the line \(E_m\le3M^2\). A sharper bound uses only the first two moments,
\[
 E_m\le B=\frac M3(6M-4\Re c_1-2\Re c_2).
\]
Indeed apply weighted Cauchy–Schwarz to \(\sum w\lambda^m P(1,\lambda,\lambda^2)\). The squared projected norm in the integrand is \(3-|1+\lambda+\lambda^2|^2/3\). Conversely any finite uniform \(E_m\) bound gives bounded first differences, hence at most linear coefficient growth. Thus each bound for all m is equivalent to the line assertion. Even \(\limsup E_m^{1/(2m)}\le1\) suffices by telescoping the differences, with any base greater than one.

If a violation exists, put \(R=\max|1/r|>1\) and let \(K\) be the number of distinct nearest poles. A block of \(K\) consecutive first differences has norm bounded below by a positive multiple of \(R^m\) for all sufficiently large starting m. Subtract the principal parts of those poles and apply Cauchy's estimate on a slightly larger disk still strictly inside the unit disk and free of further poles. The leading terms for \(c_{m+1}-c_m\) are \(\sum_{j=1}^K a_j(\lambda_j-1)\lambda_j^m\), \(a_j\ne0\), with error \(O(R_1^m)\), \(R_1<R\). The vector over the block is an invertible Vandermonde matrix times the leading amplitudes, plus this smaller error. Its least singular value is positive. Since \(E_m\ge|c_{m+1}-c_m|^2/3\), the maximum energy in each such block is bounded above and below by positive constants times \(R^{2m}\). This defeats persistent cancellation. K and the constants need not be known to run the observation. A fixed small number of samples cannot certify the infinite bound.

For the January functional use a unitary three-site DFT, with the second grid coordinate constant and normalized, and a binning separating DC from the two modes of equal nonzero radius \(r_*=1/a\) in signed indexing. A new optional constant reference \(u\mathbf1\) is added **after** centering. On a real triple,
\[
 \Psi_m=\frac{r_* E_m}{\varepsilon+3u^2+E_m},
 \qquad E_m=(\varepsilon+3u^2)\frac{\Psi_m}{r_*-\Psi_m}.
\]
Require \(\varepsilon+3u^2>0\). A fixed positive regularizer alone suffices. For complex data perform two real measurements and sum their recovered energies. For real data the explicit upper threshold from the bound is \(r_* B/(\varepsilon+3u^2+B)\) when \(B\ge0\). A violation forces arbitrarily close approaches to \(r_*\) in exact arithmetic. In finite precision the inverse is ill-conditioned near saturation. Retain unnormalized energies as a control. With no reference and \(\varepsilon=0\), each nonzero centered triple has identical spread \(r_*\), and the zero triple has undefined ratio.

## The local question at every place

At a spherical prime take \(t_m=\operatorname{tr} A_v^m\). It can be recovered from \(z\,d\log L_v(z)/dz\) with \(L_v(z)=1/\det(I-zA_v)\). This is another input rule. The same \(E_m\) and spread test applies. Test both \(A_v\) and \(A_v^{-1}\) when invertible. If all eigenvalues have unit modulus, \(|t_m|\le n\) and \(E_m\le3n^2\). Conversely any eigenvalue of modulus exceeding one creates an inner pole with noncanceling multiplicity in \(\sum_{m\ge1}t_m z^m\). Bounded first differences exclude it. Apply the inverse test to catch smaller moduli. With \(|\det A_v|=1\) the forward test suffices. For the normalized discriminant polynomial \(1-a(p)z+z^2\) with real trace this reduces to \(|a(p)|\le2\).

One conditional extension requires **full** local Langlands inputs and the standard temperedness dictionary. At a finite place take the semisimple matrix \(\phi_v(\mathrm{Frob},1)\) from the Weil times SL(2) parameter, with the SL(2) argument trivial. Do not substitute the diagonally twisted Weil–Deligne Frobenius. The inertia image is compact, and Frobenius powers together with inertia cover the Weil group. A semisimple matrix has bounded positive and negative powers precisely for unit-modulus eigenvalues. At an archimedean place choose a positive real generator \(e\) of the discrete scaling subgroup and use \(\phi_v(e)\) on the Weil group. The real split powers modulo integer steps lie in the compact interval \([1,e]\), and the remaining angular factors and, at a real place, the extra coset representative are compact. With semisimplicity this gives the same bounded-image criterion. This translates temperedness into local tests once these parameters and the dictionary are supplied. Standard spherical factors alone cannot implement it at arbitrary places. The argument supplies no all-place bound for actual cuspidal inputs.

## Feedback control

January §§1.1–1.2 define the radius and the ratio of its first energy moment to \(\varepsilon+\sum E\). The ratio is exactly scale invariant only for \(\varepsilon=0\) on nonzero data, or if the regularizer scales with energy. Section 1.3 uses the multiplier \(-\rho^2(1+\beta\tanh(\Psi/L))\). Section 1.4 rescales the Fourier amplitudes by \(\tau/\sqrt{\varepsilon^2+|\widehat\Theta|^2}\) with \(\tau=e^L\). We interpret the brackets as mean intensity, consistent with preservation of relative shell weights. With this reading, the output mean intensity is at most \(\tau^2\). A componentwise reading bounds each squared amplitude by \(\tau^2\) and generally changes relative shell weights. Section 1.5 first forms
\[
 \alpha(t)\big[\Theta_t+\Delta t\,\mathcal G_\Psi(\Theta_t)+
 \mathcal N(D(\Theta_t,t))\big]
\]
with \(\alpha(t)=1+\lambda H(t)/H_{\max}\) and \(\mathcal N(u)=\kappa\tanh(u/\mathrm{scale})\), then applies \(\mathcal C_\Psi\). Section 1.6 describes this loop.

Our repeated reading advances the arithmetic coefficient index. Identifying those readings with that nonlinear update would require a separate intertwining theorem. Even exact bounded normalized energy cannot provide the missing estimate. For a global rescaling, an unbounded sequence of input multiples has bounded outputs converging to the same limiting direction and radius. A finite-dimensional bound on spread alone also follows from the largest radius on the grid. The sharp condition concerns a specific threshold below that radius or the raw recovered energies for **every** index.

## Reproduction and limits

In Command Prompt, with this directory current, run

~~~cmd
conda activate torment
python -B probe.py
~~~

The probe computes \(\xi'/\xi\) at 2 from Euler-transformed alternating eta, \(\zeta(s)=\eta(s)/(1-2^{1-s})\), and log-gamma derivatives, then composes the series. The two truncations (390 and 630) at 140 and 220 decimal digits differed by at most about \(2.75\cdot10^{-103}\) over indices 0–64. The estimate \(M\approx0.41439738918\) and all 64 positive-index coefficients passed the coarse bound. Agreement estimates numerical stability only. The arithmetic run is neither an interval certificate nor an argument about the infinite tail.

Across the 62 complete positive-index triples the largest ratio of energy to the sharper threshold \(B\approx0.00487704\) was about 0.42351.

The exact rational controls use the eight eigenvalues \(R i^j,R^{-1} i^j\), \(0\le j<4\), with multiplicities and \(R=1\) or 2. Then \(t_m=4(R^m+R^{-m})\) on multiples of four and zero otherwise. Whole triples vanish for \(m\equiv1\pmod4\). Every nonzero raw triple gives the same unregularized shell fraction \(2/3\) in both models. The fixed reference separates their growth. These are detector controls. Neither example is a counterexample to the targets.

**Conclusion.** The middle-channel identity, constant bound and cancellation argument give conditional equivalences. A proof still needs an independent uniform estimate or positivity theorem for the actual series, and corresponding bounds for the full local data. Neither finite shell geometry nor normalization supplies these estimates. The test gives no cohomology or analytic continuation theorem.
