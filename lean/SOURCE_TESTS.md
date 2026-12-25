# Frozen forces, registered switches and loop work

Run `lake build TriOctagon.FrozenMotion TriOctagon.CarrierExperiment TriOctagon.LoopClosure` from this directory. The three questions use separate models and calibrations.

## GM01:EXT-02 · What the field premises determine

[The prescribed fields and test energy](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/02_fields.tex#L23) and [fixed-momentum kinetic change](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/07_bounds.tex#L102) are the starting points for [FrozenMotion](TriOctagon/FrozenMotion.lean). Take a finite ensemble of posed smooth bodies, a separate test body at \(x\) with moment \(a\), positive intensity scale and nonzero permeability. Assign the test body's dictionary mass \(m\) to gravitational response and inertia. For \(m>0\) the decaying field equations, all [virtual-work tests](RESPONSE.md) and \(m z=F\) together determine a unique tuple of potential, magnetic field, force, torque and acceleration. With \(\Phi,B\) given by the [Newton construction](NEWTON.md),

\[
F=-m\nabla\Phi+\nabla(a\cdot B),\qquad
\tau=a\times B,\qquad z=-\nabla\Phi+m^{-1}\nabla(a\cdot B).
\]

At \(m=0\) the source bound forces \(a=0\). The force and torque vanish, and every acceleration satisfies the same equation. This is why the uniqueness theorem requires a positive test mass.

For positive initial and final masses, kinetic energy at fixed canonical momentum stays unchanged exactly when the momentum vanishes or the masses agree. At the aligned entrance with the paper's wells the mass increases by \(\alpha/50000000\), so nonzero fixed momentum would give a strict kinetic loss. The main paper holds centers fixed with zero momentum. Separately, for fixed mass and the prescribed instantaneous velocity, rotation and momentum derivative, the derivative of kinetic plus test energy equals \(-\tau\cdot\omega\). These results establish consistency under the added equations. The physical identification of masses, mechanical time and a law of motion for the pose remain external choices.

## GM03:GM03-09 · The separation survives a fitted receiver

[The comparison in §6](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/06_observation.tex#L59) uses the same reached Fourier state \(q(s)\) for the stored and neutral copies. [RegisteredSwitch](TriOctagon/RegisteredSwitch.lean) takes the four [benchmark roots](TriOctagon/Benchmark.lean) for parallel and transverse preparations at separations 1 and 2. In every case

\[
 |s-1|>1/1250,\qquad h=2s-1>49/50.
\]

* On a unit common rephasing of \(q(s)\), each channel has magnitude below one. The [PHASE innovation](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PHASE_RECONSTRUCTION_AND_STATIONARY_SUPPORT_AXES/publication/v0.1/manuscript/observations.tex#L24) has magnitude below \(1/2\). Even if the observer memory starts at \(h\), sampling this reached state once decreases its value by more than \(3/625\). The unloaded GM store stays at \(h\). The test specifies the sampling order and compares the variables directly.
* Let \(y=F(q)\) be the neutral successor and \(x=q+h(y-q)\) the exposed successor. In **each channel**,
  \[
    |x_i-y_i|=2|s-1|\,|y_i-q_i|>5561/125000000=0.000044488.
  \]
  No common complex reading can be within \(0.000022244\) of both predictions. This bound takes the gain and preparation as exact.
* Every passive observer leaves the native output at \(y\). With all exchange gains off, RX and WT keep the chosen receiver value but also leave the native output at \(y\) throughout the slab. This holds for arbitrary allowed receiver and wave data, including the [matched-energy preparation](CARRIERSWITCH.md). Turning off only the added WT port is a separate control.

[CarrierExperiment](TriOctagon/CarrierExperiment.lean) combines these tests in one theorem. For each of the four choices of pose and separation, `all_registered` proves a unique registered gain with all the following properties. The unloaded store persists for every line-work input. The exposed and neutral copies obey the matched displacement relation. Every common unit phase fails the PHASE admission test and gives the observer gap. For arbitrary admissible wave data and incoming trace there exists a switched-off exchange trajectory matching the intended store energy **at every time**. Its native output remains the neutral successor, with the discrepancy above in all three channels.

The theorem concerns the named direct comparisons. It leaves open any new preparation, feedback mechanism or energy calibration. [The scale ambiguity](BINDINGS.md) explains why observing the multiplier history alone cannot recover absolute work.

## GM05:C21 · A donor and a response law are independent choices

### How much reserve would suffice?

[LoopReserve](TriOctagon/LoopReserve.lean) tests the [added source impulse](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/03_source.tex#L50). No constant coefficient of native intensity change can fund every empty launch. At the aligned real state the intensity changes and loop work vanishes, forcing that coefficient to zero. The Fourier launch then has a strictly positive unpaid cost for \(L>0,\ \alpha\ne0\).

For a prescribed sequence of mean states \(j_n\) with no intervening change in means, let \(E_n=L|j_n|^2/2\). A hypothetical reversible account starts with \(B\), pays the signed jump cost and receives any returned work. A unique nonnegative balance path exists exactly when

\[
  E_n-E_0\le B\quad\text{for every }n.
\]

At matched initialization with a constant common offset the left side becomes \(L\alpha^2(|W_n|^2-|W_0|^2)/3\). An empty launch followed by exact withdrawal still requires the full initial launch cost despite zero net work. This accounting test assumes the ability to absorb refunds and supplies no physical donor. It excludes unmodeled interjump changes of the means.

### Equal launch work can hide a different receiver

[The scope table](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/05_scope.tex#L53) leaves the law acting on a second triad open. [LoopWitness](TriOctagon/LoopWitness.lean) constructs a mathematical witness for this gap. For a complex triad \(z\), reflection of its common component after conjugation gives

\[
  Rz=\overline{z-\tfrac23(\textstyle\sum_i z_i)\mathbf 1},\qquad
  C(Rz)=C(z)-\tfrac23\Gamma(z)\mathbf 1.
\]

This involution preserves intensity and the signed planar \(W\), while reversing \(\Gamma\). Compare the unchanged native successor \(F(q)\) with a hypothetical rule that returns \(R(F(q))\) only for a negative signal. The two rules agree in silence. At any one step with the same input, both yield the same three mean increments and work. At the Fourier launch the two possible successors have opposite nonzero \(\Gamma\), so no common unit phase relates them. Measuring \(\Gamma\) would distinguish them. The witness proves ambiguity in the specified one-step quantities only. It gives no equivalence of later trajectories and adds no receiving rule to the kernel.

### Both ambiguities occur for the finite receiver

[LoopClosure](TriOctagon/LoopClosure.lean) applies the [finite-disk sign theorem](TriOctagon/NativeRim.lean) for positive gains and \(R\ge100w\), under the stated integral representation and steady reading assumptions. The Fourier and conjugate launches have equal positive cost and give opposite nonzero readings. An arbitrary recorder can keep these signed values. A second triad that follows only its native dynamics has the same trajectory for either input, so even its entire trajectory cannot distinguish the signs.

For an explicit test of nonuniqueness, prepare the second triad independently at the Fourier state. Both the unmodified rule and the hypothetical rule above agree in silence and on the positive reading. On the negative reading the hypothetical rule reverses the hidden component. Every split of the source cost between two sufficiently funded accounts remains compatible with either one-step response. The proof concerns identifiability from the stated quantities. It assigns no physical exchange law between the two bodies.
