# Native extraction, exchange and cadence

## Invariants between jumps

[Capacity](TriOctagon/Capacity.lean) uses a right-handed orthonormal frame whose last axis is the kernel direction $e$. The pair $(u,v)$ gives the first two components of $\mu K^\top y$. The [exchange equations](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIPROCAL_CHIRAL_EXCHANGE/publication/v0.1/manuscript/capacity.tex#L4) are hypotheses on differentiable native coordinates for all real exchange times. Existence of the coupled transport solution has its own entry, RX-01.

* `bilinear` differentiates $Z=\sum_i x_i^2$. `projection` differentiates the signed Hermitian form $j=I-2|x_3|^2$, with $I=\sum_i |x_i|^2$. Both derivatives vanish.
* `ceiling` bounds the net native debit by the lesser of $\alpha(I-|Z|)/2$ and $\alpha |x_3|^2$ at the initial time. This concerns **net change**. External stock present at the start counts separately.
* `feasible`, `attained` and `least` solve the [common invariant level problem](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECOVERABLE_TRANSFER_AND_PROJECTION_CAPACITY/publication/v0.1/manuscript/projection.tex#L74). Feasibility is $j\ge -|Z|$. The exact minimum of $I$ is $\max(|Z|,j)$. Two explicit families of complex triples attain it, including at $Z=0$. A particular exchange orbit may visit only a subset of this level.

## The finite native jump

[Cadence](TriOctagon/Cadence.lean) implements the [native-first order](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIPROCAL_CHIRAL_EXCHANGE/publication/v0.1/manuscript/hybrid.tex#L30) at the level of maps. The exchange flow preserves total storage by hypothesis. With both couplings zero the core equations freeze the native coordinates. Iterating with the source-off translation group and a constant receiver gives the native iterates and free propagation at the cumulative dwell time.

* `telescope` uses exactly the jumps $k$ through $k+N-1$ from one pre-jump sample to another. `recovery` subtracts the baseline with a strictly positive initial external stock. `indexed` uses the floor at the start of the **current exchange interval** and the cumulative baseline including the current jump. See the [finite accounts](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_F_STEPPING_EXCHANGE_CADENCE/publication/v0.1/manuscript/accounts.tex).
* `witness` uses a simple illustrative native input. All channels start at one, all wells equal two and the update strength is one. For any graph and phase coefficients the aligned channels become two. With native scale two the floor moves from 3 to 12 and capacity remains zero. This is a mathematical witness separate from the paper's numerical preparations.
* `small` proves the [one-step limit](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_F_STEPPING_EXCHANGE_CADENCE/publication/v0.1/manuscript/cadence.tex#L2) from right continuity and the identity at dwell zero. At an input moved by the native step the displacement divided by dwell tends to positive infinity.
