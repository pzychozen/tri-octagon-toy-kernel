# Receiving, return and feedback

The transport paper distinguishes the old reciprocal exchange (RX) system from the added waves and receiver (WT). These proofs use the [stated characteristic solution and preparation](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/07_preparation.tex#L73). Existence and uniqueness of the full coupled evolution remain separate.

## Zero coupling

[ZeroPort](TriOctagon/ZeroPort.lean) substitutes $\kappa=0$ in the near-end equations. For every incoming $b$, the added force vanishes, the outgoing wave is $-b$, and the near power is zero. The old carrier integral therefore has the RX source alone. The other RX equations are unchanged by construction. Under uniqueness this recovers the original RX evolution for **any** added preparation.

A receiver field in the kernel of the adjoint, with the transport lines initially empty, can hold positive constant stock. A scalar channel equal to zero and a vector field normal to the carrier plane have zero pointwise tangent projection. The far output and derivative then vanish. Nonempty preparation alone does not imply activity.

## Positive coupling with a carrier preload

[Preload](TriOctagon/Preload.lean) uses [the early interval in §8](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/08_activity.tex#L24). The initial carrier has $p=P>0$ and zero circulation. The native core, old receiver, added lines and added receiver start empty. The old receiver can evolve. Write $d$ for minimum delay.

1. `early` extracts the lower bound $p>P/2$ on a sufficiently short interval from uniform convergence at launch. For the scalar receiver integral use $g=2\kappa a_o/(\beta_G d_X(s))$ and $m=m_0(X)/\beta_G$.
2. `reaches`, `scalar` and `receiving` use continuity of delay in each coordinate, an attained minimum and positive measure on every nonempty relative open set. This covers a minimizing tip or elbow. The scalar square gives positive receiver stock for $d<t<d+\varepsilon$. Conservation and nonnegative other stocks give the upper bound $LP^2/2$.
3. `early_forcing` and `elapsed` bound the early integral using clearance, the initial amplitude envelope and a contraction estimate. On the shorter interval $2d<t<2d+\varepsilon$, `backward` compares the far effort with the arrival on each channel with $\theta<t/2$. It uses $\varepsilon<\beta_G\delta_w^2/(16a_o^2ML)$. The return is strictly negative on that set. `return_energy` yields a nonzero squared integral.

The theorems take the early regularity, solution formulas, integrability and pointwise bounds of the indicated representative as inputs. For time traces defined only almost everywhere, the return conclusion applies almost everywhere. A nonzero incoming wave may vanish under projection. This result supplies no native recovery or autonomous launch from empty storage.
