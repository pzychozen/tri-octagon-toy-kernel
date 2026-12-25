# A sign at a finite distance

[GM06 receiver proof](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/04_receiver.tex) · [Loop estimates](LOOPBOUNDS.md)

Run `lake build TriOctagon.NativeRim` from `lean`. This proof derives the three error terms used in `ReceiverBound.sign`.

## GM06 · C16

[Translation.lean](TriOctagon/Translation.lean) bounds motion from the common origin to each source center by differentiating along the displacement. The separate centered Taylor estimate integrates the source disk about **its own center**. This keeps the translation term of order $R^{-4}$ even though the centered remainder is of order $R^{-5}$.

[NativeDisk.lean](TriOctagon/NativeDisk.lean) uses the actual three normals and centers in order 2, 0, 1. `aggregate` derives the signed projection $\alpha\cdot57/400000$ from the launch weights. `central_sum` recovers the leading term. `one` bounds the combined translation and centered source error for one disk.

[NativeRim.lean](TriOctagon/NativeRim.lean) uses the receiver center $R e_z$, normal $e_y$ and rays $(\sin\theta,0,\cos\theta)$. The coordinate origin is the source body center. `clearance` bounds every point pair on the two disks. `bundle` also controls an open neighborhood for differentiation. `three_terms` combines both source estimates and finite receiver averaging for $a=b$,

$$
|\bar H-h_{\rm lead}|
\le gJ_*\left[
\frac{6a^2\ell}{(R-\ell)^4}+
\frac{3a^4}{2(R-\ell-a)^5}+
\frac{3a^4}{2(R-\ell-2a)^5}
\right].
$$

`signed` proves the strict one-third relative bound for all $R\ge100w$, positive $g,w,\alpha$, and the actual $a=wR_\Gamma,\ell=wK_c$. The sign is negative. `reversal` negates the full reading exactly for the opposite launch. The source disk frames admit arbitrary unit directions rotating as sine and cosine, so the bound covers the given orientations.

`Integrals` lists the required integrability. `measure` connects this area result to a rim record under the regularity conditions in [Green.lean](TriOctagon/Green.lean) and the stipulated GM04 Hessian representation of its curl throughout the disk. No impulse or feedback in the native dynamics is inferred.

## GM06 · C17

`sampled` uses that connection at $R=100w$. It derives the clearance and continuous budget internally and proves the sign of the actual 1,024-term sum. It takes the closed $C^2$ trace and the paper's second-derivative estimate as hypotheses. The result concerns the prepared plateau and exact signed readings.
