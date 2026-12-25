# Can the observer certify the successor?

[PassiveContract.lean](TriOctagon/PassiveContract.lean) extends the [seven-term account](AXIAL_LEDGER.md) and [matched recurrence](HISTORICAL.md). Run `lake build TriOctagon.PassiveContract`.

## Prediction and a supplied pair

For a valid ordered input triad, `query` evaluates the forecast using the input and the seven terms. No supplied sample gives only a prediction. An index mismatch is rejected. With an adjacent index it returns a comparison of actual minus predicted skew areas. `comparison_zero` proves the residual vanishes for the exact native successor.

The converse fails. For every nonzero successor \(w\), supplying \(-w\) at the right index yields exactly the same area comparison. All signed bilinear areas agree under this common half-turn. `false_parent` rules out using even an exact zero area residual to establish provenance. The two complex states remain distinguishable to an observer retaining their registered phases.

## Comparing histories

`erase` allows arbitrary stateful passive observers to read both samples. Dropping their auxiliary state recovers the exact native trajectory after any number of updates. Under the [matched coefficients](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/KERNEL_HISTORY_AND_COMPARISON/source/KERNEL_HISTORY_AND_COMPARISON_v0.1.md#L50), the historical polar and current trajectories therefore agree at every index including zero exactly when the starting triads agree. The observers may have different types and initial values.

There is a simple independent coefficient check. At \(x=(1,1,1)\) the graph term vanishes. At onsite coefficient \(1/20\) with each well \(k_i>-19\), one native step gives \(k_i=20|F(x)_i|-19\). No choice of graph coupling or phase strength can hide a different well from this test. This one probe cannot identify those other parameters.

## Separate executable evidence

I checked the [frozen contract](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/K0_AXIAL_OBSERVATION_EXTENSION_v0.1.md), [facade](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/api.py) and [tests](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/tests/test_axial_observables.py) at the same source revision as the register. A clean Git checkout with original bytes reported package 0.2.0, axial API 1.0.0 and AXIAL_M1_V1. All 18 tests passed with `python -B -m unittest kernel_physics.tests.test_axial_observables` from that source root. A preliminary partial working copy with converted line endings failed the fixture digest and live provenance checks. The clean checkout resolved both without modifying the tests or reference.

Lean checks the exact mathematical protocol. The production lineage, strict facade conversions, all binary64 branches, nested outputs and versioned package identity are outside this theorem. The software checks supply separate evidence.
