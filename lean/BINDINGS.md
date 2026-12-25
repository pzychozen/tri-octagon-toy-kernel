# What a complete observation record still leaves open

[Bindings.lean](TriOctagon/Bindings.lean) · [Storage and calibration](ACCOUNTING.md)

## GM03 and the receiving law

[The comparison](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/06_observation.tex) requires a calibrated energy, a prepared initial value, a coupling and a specified update after unloading.

* `freeze` proves the 1% moving average stays at its initial value through a finite interval exactly when every input on that interval already equals the initial value.
* `passive` covers any auxiliary state whose update leaves the ordinary native successor unchanged. When the neutral copy moves and the on-gain differs from one, such a passive update misses the exposed successor on the first unloaded step. The hypothesis on the native projection matters. A still-coupled extension need not have it.
* `rescale` keeps the entire multiplier record fixed. With geometry and path coefficients \(p_n,q_n\) fixed and work \(\alpha^2p_n+\kappa^2q_n\), the substitution \((\alpha,\kappa,S)\mapsto(c\alpha,-c\kappa,c^2S)\) preserves every store residual and the same initial condition for \(c>0\). The store energy at the initial value changes by \(c^2\). Hence `no_energy_decoder` rules out recovering that absolute scale from the two scalar histories even if the work coefficients and load schedule are known. Independent calibration can break this ambiguity.

## GM05 and an externally worked launch

[The scope of the loop readout](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/05_scope.tex) leaves the donor and a receiving input law unspecified. `donors` constructs two different nonnegative final accounts with the same launch, initial funds and conserved total whenever each donor could cover the cost. `receiver` gives two possible mathematical extensions of any fixed passive data and prior triad. They even agree on output intensity and planar moment, while their remaining signed component reverses. These are logical witnesses only. No donor or receiving rule has been added to the model.

Both source comparisons retain partial status. These proofs handle specific obstructions. They do not provide an exhaustive source comparison, establish feedback for every WT path, identify a physical store or exclude a future correspondence.
