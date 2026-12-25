# Three carrier loops

The [source calculation](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/03_source.tex) separates two maps. A native step changes the complex triad and its planar axial readout $W$. A proposed impulse changes the three loop means by $\alpha D(W^+-W^-)$ with $D=(2/3)T^\top$. The Lab dynamics remain unchanged.

## Which quantities are visible?

[Ports](TriOctagon/Ports.lean) puts the normals in circle order 2, 0, 1. For each yaw $t$, the triad $(-i\sin t,-i\cos t,1)$ and its complex conjugate have intensity two and identical zero readings at both old source ports. Their axial readouts have opposite signs with squared magnitude at least $1/2$. No decoder of that instantaneous pair alone can recover $W$ on all inputs.

For scalar projections of a **single** vector, multiplying the ordered samples by $(2/3)T$ recovers exactly its horizontal projection. This statement transports to a rotated frame. The [actual placement](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/01_coaxial.tex#L89) has three distinct centers at positive width. Treating the [disk averages](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/05_scope.tex#L6) as samples of one vector would need an extra hypothesis.

## Which current reverses?

[LoopLift](TriOctagon/LoopLift.lean) describes every solution of $Tj=\alpha W$ for planar $W$. Write $j=\alpha DW+\beta e$ with $e=(1,1,1)$. For equal lengths and weights, storage exceeds the minimum by $3L\beta^2/2$. A source reversal sends $j$ to $-j+2\beta e$ and costs zero net work. Imposing a separate change $d$ in the offset costs $3L\beta d+3Ld^2/2$.

At the paper's Fourier input, the exact native step and the added impulse from empty carriers give $(\alpha\sqrt 3/600000000)(-28501,2,28499)$. Conjugating the input negates the launch. The construction specifies no donor for the required energy.

## Storage and travel times

[LoopWork](TriOctagon/LoopWork.lean) takes a finite measure of total length $L$, integrable profiles and integrable squares. A uniform addition preserves each centered profile. The signed change in three-loop storage is $L(j\cdot d+|d|^2/2)$ for increment $d$. The Fourier launch costs $270750001 L \alpha^2/40000000000000000$, positive for positive length and nonzero gain. Unloading can return energy. During active exchange the paper's example has $\dot W=-8\mu e_x/\sqrt 7$ even though the old carrier mean stays fixed. The next impulse preserves the discrepancy.

[CarrierMean](TriOctagon/CarrierMean.lean) checks translation of the two periodic characteristic means, the mild integral through a bounded mean functional, and the centered circular moment $\pi a^2 j$ along its normal. An empty inherited loop cannot acquire this moment. Other field components may change.

For WT the same functional acts on the [return term](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections). The signed projected return enters both the rate and the damped history integral. With empty preparation, a silent far boundary before the first transit and the corresponding almost-everywhere silence of the projected return before two transits give zero mean on that interval. The transport solution, bounded mean and characteristic formulas are premises. No uniqueness or existence result for the full PDE is inferred here.

## Inherited results

The [source correspondence](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/01_native.tex) reuses the recurrence and the restricted linear attachment. [Symmetry](TriOctagon/Symmetry.lean) includes the zero-prestage qualification, [Descent](TriOctagon/Descent.lean) fixes the tuple and the coherent domain, and [Equivariance](TriOctagon/Equivariance.lean) fixes the representation. The internal potential is separate from a gravitational potential. None of these inherited results assigns a physical field to the triad.
