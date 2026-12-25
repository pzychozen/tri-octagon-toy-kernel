# The GM03 switch-off test

[Spatial response](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/04_spatial.tex) · [Matched copies](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/05_test.tex) · [Observations](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/06_observation.tex) · [Rational brackets](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM03/CHECK_RESULTS.json)

The experiment gives an exposed body and a fresh control **the same reached native state** $q_1$. With the switch set to zero, the control advances by $F(q_1)-q_1$. The exposed copy must advance by $2s_{\rm on}-1$ times that vector. A different placement generally reaches a different $q_1$ and needs a separate control. The rule belongs to the proposed store extension. The native update $F$ is unchanged.

Build all four modules from `lean` with `lake build TriOctagon.Switch TriOctagon.Direction TriOctagon.Spatial TriOctagon.Benchmark`.

### Matched copies and work

[Switch.lean](TriOctagon/Switch.lean) uses the midpoint and line-work definitions in [Stores.lean](TriOctagon/Stores.lean).

* **GM03-03 and GM03-10.** `persistent` and `sustained` show that every zero-load step keeps its incoming multiplier. `doubling` applies to the departure from unity. `matched` gives the vector prediction. `rejects` excludes every choice of the two scales and line works when the registered displacements violate it. `distinguish` shows that a non-neutral exposure has a different next state whenever the control displacement is nonzero.
* **GM03-05.** `switch_work` computes the change at fixed state and geometry. `geometry_work` varies the center line and separation with the source moments held fixed. `simultaneous_work` gives the product rule along a differentiable joint intervention. Other energy accounts require separate terms.
* **GM03-06.** `recovered` projects a registered displacement onto the known nonzero native direction in a real inner-product space. `perpendicular` and `residual_iff` give the exact directional test. `error_bound` limits the gain error by the displacement error divided by the direction length.
* **GM03-07.** `scale_balance` and `scale_iff` use the change in energy at the **loaded endpoint**. `sensitivity` differentiates the ratio estimate along an arbitrary differentiable measurement path. `neutral_independent` shows why an exactly neutral trial carries no scale information. The estimate requires a nonzero load and $s\ne0,1$.
* **GM03-08.** `ratio_row` assumes zero baseline mass and the stated two-term energy change. `recover_ratios` solves two independent rows for $G_N\alpha^2/S$ and $c_m\kappa^2/S$. `common_scale` proves invariance under $(\alpha,\kappa,S)\mapsto(c\alpha,c\kappa,c^2 S)$ for $c>0$ and under changing the sign of $\kappa$. `Benchmark.identified` verifies positive determinant using the first parallel root and any transverse gain in the box.

### A nonzero direction

[Direction.lean](TriOctagon/Direction.lean) uses [the native Fourier preparation](TriOctagon/Magnetic.lean) and [its exact path](TriOctagon/FourierBox.lean) for $1/2\le s\le3/2$.

* **GM03-04.** `path_sum` and `coupling_small` bound the common graph term. `second_pre` and `regular` imply $|v_i|>170981/200000$ and $|\Omega_i(s)|-|v_i|>5561/200000$. `component` and `direction_length` give the nonzero displacement bounds after the modulus-preserving phase step, including when its kick is nonzero.
* **MR01 and MR02.** `recover_middle` gives $s=20(1-|\Omega_B|)$ on this calibrated first path. `middle_test` substitutes this measurement into the necessary next-step complex displacement test and proves the control term is nonzero. Agreement in one channel leaves the others unchecked.

### Spatial predictions

[Spatial.lean](TriOctagon/Spatial.lean) and [Benchmark.lean](TriOctagon/Benchmark.lean) use the fixed-center, equal-store, identical Fourier bodies with the same pose and zero baseline mass.

* **GM03-01.** `coverage` admits every unit direction under the prescribed load bounds. `contraction` proves the factor $73/2880$ in each component of the simultaneous map when both input differences are bounded by $D$. The other component follows by exchanging the gains. [FourierBox](FOURIERBOX.md) supplies the box, symmetry and unique solution. `scalar` and `sign` show that the ordinary endpoint work controls the sign of $s-1$. With $z=\cos^2\theta$, `endpoint` requires the squared projection of the center line onto the ordinary endpoint moment to equal $z$ times its squared length. `locus`, `threshold` and `interior_angle` establish the neutral criterion, critical distance and unique interior angle below threshold.
* **GM03-02.** `values` evaluates the exact squared cosine at the benchmark and the radical for $r_\star/r_0$. `direction` uses the varying moment $W(s)$ throughout the loaded calculation. `allowed` covers every distance ratio $r/r_0\ge1$, subject to the paper's separate physical disjointness assumption. `exact_test` clears the residual by the positive factor $4s$. `bracket` uses strict increase of the original residual. `start_parallel`, `start_transverse`, `doubled_parallel` and `doubled_transverse` recompute the endpoint signs and verify all four enclosures of width $2^{-100}$.

**GM03-09 remains a source comparison.** The [claim ledger](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM03/CLAIM_LEDGER.json) compares the PHASE, RX and WT assumptions. The proofs above leave the physical carrier, calibrated clock, apparatus, registration and independent work measurements open. The bracket results are conditional mathematical predictions.
