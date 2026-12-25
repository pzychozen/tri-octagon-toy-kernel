# Spatial traces and weak source work

[Two cuts, INT-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_INTENSITY_AND_CONDITIONAL_CARRIER_CROSSINGS/publication/v0.1/manuscript/geometry.tex#L78) · [Work theorem, PAIR-II-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/PAIRED_DRIVING_EXTERIOR_IDENTIFIABILITY/publication/v0.1/carrier.tex#L48)

These proofs extend [the cut calculation](CUTS.md) and [the strong work estimates](CARRIERWORK.md) to lower regularity. They concern the conditional C1 fields. They do not identify native states with solutions of that field law.

## Absolute continuity on the measured arc

[ArcTraces.lean](TriOctagon/ArcTraces.lean) uses \(L^2((l,r])\) with Lebesgue measure for the two fields, the source and the spatial derivatives. The namespace is `TriOctagon.ArcTraces`.

- `Rep` uses the one-dimensional \(H^1\) representative convention. The chosen real function is absolutely continuous on \([l,r]\). It represents the given \(L^2\) class almost everywhere and its derivative represents a second \(L^2\) class almost everywhere. Pointwise traces use that continuous representative.
- `pairing` identifies the Hilbert inner product with the interval integral. `traces` proves \(\langle p,r_s\rangle+\langle r,p_s\rangle=[pr]_l^r\) by absolutely continuous integration by parts. `periodic` cancels the endpoints under periodic identification. `Law` requires the two strong time derivatives specified by the C1 equations. `restricted` derives the boundary formula used by the abstract cut theorem.
- `Solution` instantiates the shorter arc at the two exact cut positions. The two time paths are absolutely continuous into \(L^2\), spatial representatives are supplied for their values, and the evolution and source representation hold at almost every time in the integration interval. The representative functions are provided for all times to identify the two definitions of storage as functions. Their evolution outside the time interval is unrestricted.
- `arc_eq` identifies \(\int_{s_+}^{s_-} e\,ds\) with squared Hilbert norm divided by two. `arc_ac` proves absolute continuity of this storage. `arc_ae` proves its derivative equals the restricted source work less the two signed cut powers almost everywhere. `arc_integrated` integrates the actual measured arc storage over arbitrary time endpoints.

## Distributional local balance

[WeakWork.lean](TriOctagon/WeakWork.lean) works on any spatial interval \([l,r]\), with independent time and space variation in a test \(\psi(t,s)\). The namespace is `TriOctagon.WeakWork`.

- `M` is the continuous bilinear multiplication map \(L^\infty\times L^2\to L^2\). `mult`, `self_adjoint`, `weighted` and `tested_eq` identify its action and the weighted storage integral.
- `spatial` performs absolutely continuous spatial integration by parts with matching endpoint values of \(\psi p r\). This allows both periodic profiles with periodic tests and interior tests vanishing at the two spatial endpoints.
- `ac_apply`, `ac_inner` and `tested_ac` preserve absolute continuity through the pairing. `tested_diff` differentiates it, retaining the term from the time-varying test. `weak_derivative` combines both derivatives with the evolution.
- `distributional` proves interval integrability of the summed expression and

\[
\int_a^b\left(\int_l^r e\,\partial_t\psi\,ds
+\int_l^r j\,\partial_s\psi\,ds
+\int_l^r \psi p g\,ds\right)dt=0.
\]

This is the weak form of \(e_t+j_s=pg\). The test path is absolutely continuous in \(L^\infty\) and vanishes at the integration times. At almost every time `Slice` specifies an absolutely continuous spatial representative, a strong \(L^\infty\) time derivative represented by the pointwise temporal derivative, and continuity in space of that derivative. The fields are absolutely continuous in \(L^2\) time and satisfy `Law` almost everywhere.

These are conditional solutions and tests with the stated regularity data. The files do not build a Sobolev solution from initial values, prove the equivalence of alternate definitions of \(H^1\), or supply point traces for arbitrary spatial \(L^2\) data.

Run `lake build TriOctagon.ArcTraces TriOctagon.WeakWork` from the Lean directory.
