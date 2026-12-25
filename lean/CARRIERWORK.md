# Signed source work on a periodic carrier (PAIR-II-01)

[Paper II, C1 and the work theorem](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/PAIRED_DRIVING_EXTERIOR_IDENTIFIABILITY/publication/v0.1/carrier.tex#L48) · [Lean source](TriOctagon/CarrierWork.lean) · namespace `TriOctagon.CarrierWork`

The driving law here is a conditional field model. The fields \(p,r\) satisfy \(p_t+c r_s=g,\ r_t+c p_s=0\). The drives \(u,v\) are independent data, and \(g=ua+vb\) for two spatial profiles \(a,b\). These theorems do not assign a native energy cost to either drive.

- `local_balance` derives \(e_t+j_s=pg\) where the partial derivatives exist, for \(e=(p^2+r^2)/2\) and \(j=cpr\). `periodic_parts` integrates the product derivative for differentiable periodic spatial representatives when the two products are interval-integrable.
- `Evolution` takes strong temporal derivatives in a real inner-product space and the periodic integration-by-parts identity for the spatial derivative data. In the intended \(L^2\) realization, that identity follows from periodicity with suitable regularity. `signed_work` proves \(E'=u\langle a,p\rangle+v\langle b,p\rangle\) for \(E=(\|p\|^2+\|r\|^2)/2\). `Path` adds continuous traces and drives on a finite interval with evolution on its interior. `integrated_work` and `source_off` give the integrated identity and conservation.
- `tent_integrals` evaluates twice the mass and squared mass on one affine half of the centred tent. `Profiles` requires two orthogonal profiles of squared norm \(2/(3\epsilon)\), \(\epsilon>0\). The estimates need only those inner-product data. `source_sq` evaluates the source norm. `work_bound` bounds work from above, and `negative_work` exhibits negative work when \(p=-Tg,\ T>0,\ g\ne0\).
- `sqrt_estimate` integrates the derivative of \(\sqrt{E+\delta^2}\), then removes the regularization, allowing zero initial energy. With `time_cauchy`, `finite_time` proves both inequalities, writing \(F=\sqrt{u^2+v^2}\).

\[
\sqrt{E(t)}\le\sqrt{E(0)}+\frac1{\sqrt{3\epsilon}}\int_0^t F(s)\,ds
\le\sqrt{E(0)}+\sqrt{\frac{t}{3\epsilon}}\sqrt{\int_0^t F(s)^2\,ds}.
\]

- `mixed_storage` retains the cross term for blended fields.

The module proves conditional estimates for given solutions. Construction of the periodic Sobolev solution, a distributional product rule at nonsmooth points, the embedding of actual translated tents into \(L^2\) and extension to mild time-\(L^2\) inputs remain outside this proof.

Run `lake build TriOctagon.CarrierWork` from the Lean directory.
