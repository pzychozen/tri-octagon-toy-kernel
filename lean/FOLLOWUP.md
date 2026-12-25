# Further proofs by research claim

Use the [claim register](COVERAGE.md) for precise statements, source locations and links to the checked declarations. The scope below describes the new steps beyond the first proof collection.

## What the clock reads

[Envelope](TriOctagon/Envelope.lean) completes the default sampling check of [Paper E](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_E/v0.1.1/PAPER_E_Z_MANIFOLD_v0.1.1.md). With nonzero frozen amplitude and the recorded decimal lock $61/250$, every integer tick misses both continuous extrema. This is a strict inequality over the reals. The zero-amplitude case has no distinct extrema.

For any input sequence, arbitrary sampled angles, positive decay and times tending to positive infinity, the staged scalar tends to zero. The same conclusion need not hold for the chiral part of the display. Under constant input the historical committed average tends to its innovation. At $(i,i,i)$ and angle $\pi/6$ with lock zero, the committed scalar tends to $1/2$. The [pure read](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/z_manifold.py#L262-L265) is modeled as returning the reading and the original stored coordinate. Finite repetitions preserve the latter. This is a theorem about the formal state-passing model. It does not verify the Python interpreter.

## Why a zero channel matters

[ZeroStratum](TriOctagon/ZeroStratum.lean) follows [NRG, complex coherence](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/observables_closure.tex#L190-L244). When every prestage entry is nonzero, the imaginary part of the cubed normalized coherence gives each pair kick. At zero, use $x=(1,-1,0)$ and $y=e^{i\pi/6}x$. Their raw coherence agrees. Set $\epsilon=g=0$ and $\lambda=1/10$. The output entry with zero-based indices $(0,1)$ is $-1$ for x and $-e^{-i/5}$ for y. Even their real parts differ. This is stronger than a failure of rotation equivariance alone, since the raw observation can discard a common rotation.

## Which recurrence is meant

[Harmonics](TriOctagon/Harmonics.lean) derives $d_i=3\lambda\,\mathrm{Im}(S\exp(-3i\theta_i))$ from the pair law, including at zero with the selected convention. $S$ averages the three harmonic phasors. At $(1,i,i)$ the first-harmonic sum is 2 at the first channel, its average is $2/3$, and the third-harmonic sum is $-2$. The amplitude-only map is recovered at zero kick strength. The [historical chronology](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_01_complex_triad/TRIOCTAGON_ATLAS_01_CLOSEOUT_v0.1.md#L55) is a source record. The formal statements distinguish these equations and make no assertion about invention dates.

[Attachment](TriOctagon/Attachment.lean) gives the constrained real-linear coordinate equivalence and shows that transporting neighboring tangent vectors before the prestage reproduces the native update at every iterate. The proof uses the specified frame convention.
