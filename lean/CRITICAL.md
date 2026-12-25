# Exact M2 data and the M3 phase projection

[Paper G, critical parameter](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex#L211) · [M2 certificate](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/evidence/branch/submitted/sources/m2_accepted_certificate.json) · [M3 theorem](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex#L306) · [Saved boxes](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/evidence/branch/submitted/sources/m3_accepted_support.json)

Run `lake build TriOctagon.CriticalCapture` here. All theorems refer to the three-site rational model of Paper G. An update is one application of its native map.

## Fixed host and spectral data

[FlipHost](M2JET.md) supplies the unique positive fixed host in the accepted dyadic box. [CriticalHost](TriOctagon/CriticalHost.lean) refines the host by checking subsolution and supersolution signs at two new rational points inside that box. A maximal coordinate difference argument places the exact host between them. Each refined interval has width \(2^{-1519}\).

[CriticalGrid](TriOctagon/CriticalGrid.lean) evaluates the same scalar expressions for the orthogonal compression as the M2 proof with directed integer rounding. It checks each reciprocal, square root and rational denominator. The internal grid spacing is \(2^{-1536}\).

[CriticalSeed](TriOctagon/CriticalSeed.lean) proves `seed`, including the original tight `mM2` bounds from the accepted certificate. It also encloses each of \(m_1,\lambda_c=(1+1/m_1)/9,\lambda=\lambda_c+1/200\) in a dyadic interval of width \(2^{-1408}\). In particular `parameter` proves that \(\lambda 2^{1408}\) lies between `lamLo` and `lamLo + 1`. No midpoint replaces the exact parameter in the theorem.

## From six coordinates to five

[CriticalProjection](TriOctagon/CriticalProjection.lean) starts from the six real and imaginary coordinate intervals at update 300. It proves that the complex anchor \(a=\sum_i u_i\Omega_i\) is nonzero. After rotating the state by \(\bar a/|a|\), it subtracts the host from the three real coordinates and projects the imaginary components onto the two orthonormal slice columns. `Data.saved` checks inclusion in all five original `values.exact_receipts.qbox` intervals, including their full binary endpoint precision.

[CriticalCapture](TriOctagon/CriticalCapture.lean) exposes `from_flight` for the propagation proof. Its sole input is the six-coordinate enclosure at update 300 for the stated parameter range. It combines the exact seed and gauge calculation with the [last update and convergence](ENTRANCE.md). The conclusion includes interior membership at 301, two limits with one common rotation, and opposite nonzero \(W_x,W_y,\Gamma\) signs. The capture index is sufficient. The theorem makes no first-entry or general-basin claim.
