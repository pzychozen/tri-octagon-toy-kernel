# The transverse field at a nonzero wavevector

[GM01 E7](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM01/GRAVITY_AND_MAGNETISM.md#L240) describes the transverse projection. [Newton potentials](NEWTON.md) establish the corresponding real-space field. This proof connects the two. The namespace is `TriOctagon.WindowMode`.

For a smooth compact window \(w\) with \(w(0)=1\), define
\[
 \widehat H_R(k)=\int H(x)\,w(x/R)\,e^{-i k\cdot x}\,dx.
\]
For any smooth compact magnetization \(M\), real \(\mu\ne0\) and real \(k\ne0\), [NewtonFourier](TriOctagon/NewtonFourier.lean) proves

\[
 \lim_{R\to+\infty}\widehat B_R(k)=
 \mu\left(I-\frac{kk^T}{|k|^2}\right)\widehat M(k).
\]

* `transverse` starts from E3 for a smooth decaying field. `potential` starts directly from the curl of the E5 potential. `constraints` characterizes this limit by the two Fourier constraints, using the earlier [mode algebra](TriOctagon/TransverseMode.lean).
* `window_exists` exhibits an admissible window. The limit holds for every such window and is independent of its shape. The ordinary integral on the right exists by compact support.
* [NewtonWave](TriOctagon/NewtonWave.lean) transfers derivatives to a compactly windowed cosine. [NewtonWindow](TriOctagon/NewtonWindow.lean) treats any smooth decaying scalar field with compactly supported smooth Laplacian. Its windowed integral grows at most on the scale of the volume, so division by \(R^4\) forces convergence to zero. Moving the Laplacian onto the windowed wave produces a factor \(-|k|^2\) and terms carrying at least one factor \(R^{-1}\). Repeating the estimate for differentiated windows removes the three remaining powers, then gives the unscaled limit.
* [NewtonModes](TriOctagon/NewtonModes.lean) identifies \(\Delta B=-\mu\,\mathrm{curl}\,\mathrm{curl}\,M\) and evaluates its two compact-source quadratures. Combining the two real limits proves the complex integral formula.

This is a smooth cutoff limit at each nonzero frequency. Absolute integrability of the full dipole field at infinity, a sharp cutoff limit and a zero-frequency formula are outside the result.
