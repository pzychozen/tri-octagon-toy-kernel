# What survives each switch

[GM03 §6](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/06_observation.tex#L59) compares the proposed store with three existing models. These proofs follow the [RX preparation and exchange](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIPROCAL_CHIRAL_EXCHANGE/publication/v0.1/manuscript/candidate.tex#L47), the [native hybrid stage](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIPROCAL_CHIRAL_EXCHANGE/publication/v0.1/manuscript/hybrid.tex) and the [WT interface](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/05_transport.tex#L103). Run `lake build TriOctagon.TrialSwitch`.

## A direct control using the Fourier preparation

[TrialSwitch](TriOctagon/TrialSwitch.lean) stores the complex triad as the six real slots \((a,b)\) used by RX. Take the actual first Fourier path \(q(s)\) for \(1/2\le s\le3/2\) and \(s\ne1\). Let \(F\) use the second native prestage and any real phase strength. The [component bound](TriOctagon/Direction.lean#L92) implies \(F(q)\ne q\).

The unloaded GM residual fixes its next multiplier at \(z=2s-1\). To test the strongest simple storage match, choose a new initial RX receiver
\[
 y=(\sqrt{S/\beta}\,z,0),\qquad S,\beta>0.
\]
This is an explicit test preparation. The RX paper permits independent receiver data. Neither RX nor WT prescribes this identification.

`CarrierSwitch.fourier_trial` proves that after the ordinary native update and with both RX gains and the WT port gain zero, at **every time in the exchange slab**,

\[
 H_R=Sz^2/2,\qquad x=F(q),\qquad x\ne q+z(F(q)-q).
\]

The conclusion allows arbitrary initial carrier waves, arbitrary incoming WT signal, and positive RX normalization weights. Even exact agreement of the storage numbers fails to reproduce the predicted update. [CarrierSwitch](TriOctagon/CarrierSwitch.lean) proves the same mismatch for any moving successor in six slots. Its `mismatch` also allows completely arbitrary receiver data.

## Switching only the WT port off

`CarrierSwitch.inherited` proves equality to the autonomous path on the entire slab when the observation map vanishes. It uses the moving-frame integral and uniqueness of the driven solution. The reflected signal is \(-b\) for every incoming trace \(b\).

`CarrierSwitch.older_active` specializes this result to the actual tent ports and registered empty launch. With positive older gains, positive slab length and nonzero initial registered drive, native debit and receiver energy are strictly positive for all sufficiently small positive times. The receiver here is RX's two-coordinate load. No activity of the separate WT receiving field is inferred.

## PHASE domain and observation memory

[FourierDomain](TriOctagon/FourierDomain.lean) proves exclusion from the [PHASE reconstruction domain](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PHASE_RECONSTRUCTION_AND_STATIONARY_SUPPORT_AXES/publication/v0.1/manuscript/setting.tex). On that domain any pair of channels has squared signed area strictly below squared dot product. The first two Fourier directions instead satisfy area squared equal to three times dot product squared, even after arbitrary real per-channel scalings and a common complex multiplier. `FourierDomain.path` covers every real loading parameter. This excludes using the stated near-alignment theorem to justify the Fourier history. Other reconstruction methods remain possible.

[Bindings](BINDINGS.md) gives the exact moving-average freeze criterion and the absolute scale ambiguity of the multiplier record. The source comparison remains documentary in scope. The Lean results check these specific equations and preparations. They leave other possible interfaces, physical calibration, and independent measurement open.
