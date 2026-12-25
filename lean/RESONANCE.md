# The first real resonance on either side of zero

[Supplement F §18](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/supplements/supplement_f_transverse_theorem_chain/TRIOCTAGON_LANE1_SUPPLEMENT_F_TRANSVERSE_THEOREM_CHAIN_SOURCE_PACKET_v0.1.md#L703) · [Resonance.lean](TriOctagon/Resonance.lean) · [Angular proof scope](ANGULAR.md)

For \(m=9/10,\ r=3/10,\ b=(2/5)(1-9\lambda)\), `Resonance.clear` quantifies over **all** five exponents at total degree at least two. No product of the corresponding entries of \((m,r,r,b,b)\) equals an entry of that list while

\[
-\frac{7}{2187} < \lambda < \frac{12579511}{3600000000}.
\]

Both \(\lambda=0\) and the historical \(1/1000\) are strictly inside. The lower endpoint has \(m^3b=r\) and the upper endpoint has \(m^9=b\). The two witnesses settle the boundary of the open component containing zero.

The proof combines the repeated exponents. A factor \(r\) forces each nonlinear product below \(r\), as do two or more factors of \(b\). A single \(b\) times a positive power of \(m\) is below \(b\) and cannot equal \(r\), by splitting the exponent at 2 and 3. For pure powers, the exact gaps \(m^{12}<r<m^{11}\) and \(m^9<b<m^8\) suffice by monotonicity.

This is one hypothesis in the analytic argument. A resonance by itself does not imply a dynamical bifurcation, and absence of resonances alone does not construct a uniform chart.
