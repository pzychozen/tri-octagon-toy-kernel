# Why the potential falls on the coherent domain

[NPC, finite descent](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_POTENTIAL_AND_CLOSED_COHERENCE/publication/v0.1/manuscript/finite.tex#L38) fixes $\varepsilon=1/10$, $g=1/60$, $\lambda=1/300$ and wells $(999/1000,1,1001/1000)$. The radii lie in $[9/10,11/10]$. The three phase lifts must fit together in an interval of width $\pi/12$. [Arc](ARC.md) proves that the full update preserves these conditions.

Let $v$ be the simultaneous prestage, $b=v-x$ and $F$ the full update. [Descent.lean](TriOctagon/Descent.lean) proves

$$
\mathcal V(Fx)-\mathcal V(x)\le -\frac{16869}{20000}\sum_i |b_i|^2.
$$

This coefficient is a valid bound. No optimality is asserted. The norm on the right measures movement **before** synchronization.

1. [PreDescent.lean](TriOctagon/PreDescent.lean) uses exact finite differences of the quartic. The endpoint radii give $\big||v_i|^2-|x_i|^2\big|\le (11/5)|b_i|$. The onsite remainder costs at most $2631/20000$ times the squared increment. The graph identity $\sum_{i<j}|b_i-b_j|^2=3\sum_i|b_i|^2-|\sum_i b_i|^2$ adds at most $1/40$. Subtracting both from one gives the bound.
2. [SyncEdges.lean](TriOctagon/SyncEdges.lean) checks every ordered phase gap and converts its contraction into the ordinary squared chord inequality. Synchronization preserves each radius, so the onsite term stays fixed.
3. [Aligned.lean](TriOctagon/Aligned.lean) shows that a zero increment forces one common phase. At a channel of least lifted angle, both neighbours contribute nonnegative imaginary parts in its frame. Their sum can vanish only if both angles agree with that minimum.
4. [Profile.lean](TriOctagon/Profile.lean) constructs an aligned amplitude profile using a monotone self-map of the closed box. A maximum difference argument gives uniqueness. `fixed_circle` proves that all its common rotations are fixed and exhaust the equality cases on the admitted domain.

The proof concerns an exact deterministic map. It assigns no potential law to runs with arbitrary settings or external samples.

## Which point does the orbit approach?

[Relaxation.lean](TriOctagon/Relaxation.lean) proves [coherent relaxation](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/COLLECTIVE_TURNING_AND_COHERENT_RELAXATION/v0.1/main.tex#L414) for every admitted entrance. The limiting bearing can depend on the entrance. The amplitude profile is unique, and its entries are strictly ordered by the three wells.

* [NestedLimit](TriOctagon/NestedLimit.lean) chooses a single real bearing in all the shrinking phase intervals. At update $n$, every channel has a lift within $(\pi/12)(1-3\sqrt{2}/200)^n$ of that bearing.
* [Increments](TriOctagon/Increments.lean) telescopes the potential bound. Since the potential is bounded below, the sum of squared prestage increments is finite. Each increment tends to zero.
* [Residual](TriOctagon/Residual.lean) combines those two limits. If $y$ is the vector of current magnitudes and $A$ is the aligned real update, then $A(y)-y$ tends to zero.
* [Comparison](TriOctagon/Comparison.lean) bounds the Lipschitz constant of $A$ by $8571/10000$ on the entire cube. In the maximum norm, $\|y-r_*\|\le 8\|A(y)-y\|$. This gives convergence of all three amplitudes.

The proof uses a vanishing residual for the amplitude limit. It does not assign the geometric phase rate to the full nonlinear state. As a separate consequence, `no_nontrivial_return` rules out a positive-time return up to any common unit multiplier in this domain, except for a fixed state with multiplier one.
