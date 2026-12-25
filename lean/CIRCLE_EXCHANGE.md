# RX-01 · Reciprocal exchange on the circle

Run `lake build TriOctagon.ExchangeWork`. All names below are in `TriOctagon.PeriodicExchange`.

The [candidate](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIPROCAL_CHIRAL_EXCHANGE/publication/v0.1/manuscript/candidate.tex#L19) is a proposed exchange stage with its own storage. The [global mild-solution claim](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIPROCAL_CHIRAL_EXCHANGE/publication/v0.1/manuscript/wellposed.tex#L4) uses a positive circumference \(L\), positive weights \(\alpha,\beta\), finite coefficients and initial data \(x\in\mathbb R^6,\ z\in\mathbb R^2,\ p,r\in L^2(\mathbb R/L\mathbb Z)\). The paper chooses \(c>0\), nonnegative exchange gains, positive registration gains and separated contacts with \(0<\varepsilon<\eta\). The energy proof works for arbitrary real speed and gain parameters and any two bounded profile ports. It does not require disjoint supports or a sharp profile norm.

[ExchangeFrame](TriOctagon/ExchangeFrame.lean) proves `matched_storage`. Every preparation has a unique continuous Duhamel solution for all real exchange times. Along it,

\[
H_{\rm tot}=\tfrac12(\alpha|x|^2+\beta|z|^2+\|p\|_2^2+\|r\|_2^2)
\]

is constant. The proof uses the following identifications.

* [PeriodicExchange](TriOctagon/PeriodicExchange.lean) constructs real \(L^2\) on the additive circle with arclength measure. `slide_ae` and `free_group` implement shifts by \(-ct,+ct\) in \((p+r)/\sqrt2,(p-r)/\sqrt2\). Measure preservation yields isometries. Continuity of pullback gives joint continuity in time and field.
* [ExchangeData](TriOctagon/ExchangeData.lean) uses intrinsic distance to \(L/2\mp\eta\) in the finite tents. `spread_ae` gives the two-profile sum and `tent_reading` gives both adjoint integrals. `chiral_value` expands the cross product. `registration` uses the three columns of the paper's fixed \(K\) with yaw \(\delta\).
* [ExchangePorts](TriOctagon/ExchangePorts.lean) takes any continuous bilinear \(D\) for the quadratic drive \(f(x)=D(x,x)\). `drive_deriv` proves its Fréchet derivative. `feedback_eq`, `receiver_work` and `source_work` identify the forcing and show the two work cancellations separately. `global_exchange` then applies the [abstract mild theorem](MILD.md).
* `unpack` and `repack` prove that \(\sqrt\alpha x,\sqrt\beta z\) and the two travelling fields are invertible energy coordinates. `prepared_norm` identifies their squared norm with \(2H_{\rm tot}\). `prepared_feedback` recovers the exact original right sides, including \(-\eta_N J(x)^*y/(2\alpha)\), \(\eta_R y/\beta\), and forcing \(B(\eta_N f(x)-\eta_R z)\) on \(p\) alone.

[ExchangeWork](TriOctagon/ExchangeWork.lean) proves `sites_C1` for the scaled core and receiver and `integrated` for all three [work accounts](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIPROCAL_CHIRAL_EXCHANGE/publication/v0.1/manuscript/power.tex#L33). Its debit and credit use the scaled variables and gains \(n=\eta_N/\alpha\), \(m=\eta_R/\sqrt\beta\). `dependence_both` gives the \(e^{K|t|}\) preparation-distance bound on each energy ball using the forward theorem and time reversal. For this candidate its hypotheses are `free_group` and `port`.

This covers the atlas statement about global mild evolution and matched storage. The additional periodic \(H^1\) regularity upgrade, generator-domain identification and distributional local work assertion in the paper remain outside this proof. No point trace is used for general \(L^2\) data. No native-step or hybrid evolution is asserted.
