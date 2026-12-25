# Why the full alternating pair attracts

[Paper G, Theorem M2](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex#L258) · [Local construction](ONSET.md) · [Full Fourier trajectory at the separate endpoint](FLIGHT.md)

Run `lake build TriOctagon.ABCMultiplier TriOctagon.ABCLocalUnique`. The main result is [`TriOctagon.ABC.supercritical`](TriOctagon/ABCAttracting.lean). For the paper's exact parameters and every sufficiently small positive \(\mu=\lambda-\lambda_c\), the original native step has a nontrivial period-two orbit. Both subsequences of every sufficiently close initial state converge to the corresponding endpoints with **one common limiting rotation**. This calculation iterates the original map. The quadratic embedding used in the supplementary scalar calculation is unnecessary for the attraction proof.

[Local uniqueness](TriOctagon/ABCLocalUnique.lean) holds among positive oriented exchange germs with the stated normalized limit. The theorem gives no explicit radius, basin or lower bound on the size of the parameter interval. In particular the separate terminal result at \(\mu=1/200\) does not follow by substituting into this theorem.

## What contracts

Write \(Q_\mu\) for the five-coordinate native quotient and \(H_\mu=J Q_\mu\) for its composition with conjugation reflection. Then \(H_\mu^2=Q_\mu^2\). The [smooth family](TriOctagon/ABCStart.lean) has \(H_{\mu(a)}(z(a))=z(a)\), \(\mu(a)=a^2\nu(s(a))\), \(Pz(a)=a\). Set \(e(a)=z'(a)\), \(A(a)=D_zH_{\mu(a)}(z(a))\), and \(\sigma=9m_1>0\).

* [Stable directions](TriOctagon/ABCStable.lean) use secants in the divided equation to prove that \(A(0)\) preserves the kernel of \(P\) and contracts it by a factor at most \(9/10\). The [critical tangent](TriOctagon/ABCEigenSymmetry.lean) has eigenvalue one at zero.
* [Parameter response](TriOctagon/ABCSuscept.lean) differentiates in the [fifth correction](TriOctagon/ABCColumn.lean) and uses reflection symmetry. It yields \(W(a)=a^{-1}\partial_\mu H_{\mu(a)}(z(a))\to\sigma e(0)\).
* [The tangent equation](TriOctagon/ABCTangent.lean) gives \(A(a)e(a)=e(a)-a\mu'(a) W(a)\). The [coefficient](TriOctagon/ABCVelocity.lean) \(a\mu'(a)\) is positive for small positive \(a\) and tends to zero.
* [ABCGrowth](TriOctagon/ABCGrowth.lean) controls both contributions in the norm \(N_a(v)=|Pv|+\|v-(Pv)e(a)\|_\infty\). On the transverse hyperplane the bound is \(19/20\) near onset. On the tangent, \(PW(a)>\|W(a)-(PW(a))e(a)\|\) implies strict contraction. The combined contraction factor can approach one at onset.
* [ABCAttract](TriOctagon/ABCAttract.lean) derives local geometric decay and summability. [ABCPhaseLift](TriOctagon/ABCPhaseLift.lean) lifts that estimate to the initial native triad and sums the common phase increments.

## Multiplier and observables

[ABCEigen](TriOctagon/ABCEigen.lean) continues the normalized left eigenpair near the simple neutral eigenvalue. [ABCLeftMode](TriOctagon/ABCLeftMode.lean) proves that its eigenvalue \(r(a)\) is even. Applying the left eigenfunctional to the tangent equation gives [the limit](TriOctagon/ABCEigenSlope.lean) \((r(a)-1)/a^2\to-2c_{\rm nf}\). [ABCEvenRate](TriOctagon/ABCEvenRate.lean) uses smoothness and evenness to bound the fourth-order remainder.

[ABCScale](TriOctagon/ABCScale.lean) and [ABCMultiplier](TriOctagon/ABCMultiplier.lean) give, at the actual exchanged pair,

\[
a^2=\frac{\sigma}{c_{\rm nf}}\mu+O(\mu^2),\qquad
0<\rho=r(a)^2=1-4\sigma\mu+O(\mu^2)<1 .
\]

`Germ.multiplier` supplies an eigenvector of the derivative of \(Q_\mu^2\) at fixed \(\mu\). This multiplier belongs to the emerging cycle. The host has a different two-step multiplier.

[ABCAxial](TriOctagon/ABCAxial.lean) gives continuous cubic remainders for the signed readouts. The positive orientation has \(W_x>0,\ W_y>0,\ \Gamma<0\), and the next update reverses all three. [ABCPrefactor](TriOctagon/ABCPrefactor.lean) certifies

\[
25.000075367 < \lim_{\mu\downarrow0} \frac{\lvert W\rvert}{\sqrt\mu} < 25.000075368 .
\]

This is a coefficient for the selected model and normalization. The [128-interval continuation](ABCGRAPH.md) identifies the same branch at the Fourier endpoint. [The new derivative estimate](CORRIDOR.md) proves attraction throughout the intervening region by pulling the reflected dynamics back to the normalized patch coordinates.
