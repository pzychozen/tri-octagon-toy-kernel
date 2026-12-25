# Paired pulses and exterior measurements

## A directional measurement

[PairedSignals](TriOctagon/PairedSignals.lean) starts with the [finite-history amplitude convention](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/PAIRED_DRIVING_EXTERIOR_IDENTIFIABILITY/publication/v0.1/timing.tex#L19). Let $p,m$ be the two temporal transforms at the mode frequency, with positive exponential sign, a common cutoff and a common reference. The contact phases are $c-d,c+d$ with $d=n\theta$. The signed difference of squared amplitudes is

$$D_n=-4\beta_n^2 \sin(2d)\operatorname{Im}(p\overline m).$$

For $s=(p+m)/2$ and $a=(p-m)/2$ the same result is $8\beta_n^2\sin(2d)\operatorname{Im}(s\overline a)$. The proof covers every cutoff and every pair of transforms. A common unit phase cancels. Swapping histories negates the difference. Real proportional histories give zero even while the drives are active. A signed sum across modes can still cancel. The proof uses the supplied amplitude expansion and makes no claim about a particular saved waveform or reconstruction of the full transport solution.

## Why a change in height helps

Use the [two-column exterior reduction](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/PAIRED_DRIVING_EXTERIOR_IDENTIFIABILITY/publication/v0.1/exterior.tex#L54). For projected coordinates $(\xi,h)$ absorb the gain, scalar moment and reciprocal projection radius into a common complex coefficient $H$. The scalar row reads $H[(\xi-ih)p+(\xi+ih)m]$, where $p,m$ now denote **traveller amplitudes**.

At zero height the sum alone is visible. `aliasing` exhibits two opposite travellers and a standing preparation with identical scalar data at every equatorial radius. `power` also shows why scalar magnitudes alone cannot separate the two travellers at any height.

With a calibrated complex clock, nonzero coefficients and $\xi k-\eta h\ne0$, two rows at $(\xi,h)$ and $(\eta,k)$ recover the pair. `registered` checks the mirror and off-height examples. One site with both calibrated sum and difference channels also suffices. This does not cover unknown independent gains or a single real snapshot.

## A direct nonvanishing test

[AngularWindow](TriOctagon/AngularWindow.lean) proves that the three moments needed for the inverses are nonzero under the paper's distance and phase bounds. It uses a common multiplier for the whole integral. Let $x=\beta d(\alpha)$, $y=\beta D$, $|D-d|\le R$ and $\beta R<\pi/2$. For $k=0$ or $1$ the real part of

$$e^{iy}(1-iky)e^{-ix}(1+ikx)$$

is $(1+k^2xy)\cos(y-x)+k(y-x)\sin(y-x)>0$. A nonnegative continuous weight positive somewhere then gives a nonzero integral. The directional channels use $k=0$. For the scalar channel `path_derivative` and `scalar_nonzero` integrate a derivative over one period using $d'=c\sin(\alpha)/d$ and $c>0$, reducing it to the $k=1$ case. These tests require positive clearance and the stated delay range.
