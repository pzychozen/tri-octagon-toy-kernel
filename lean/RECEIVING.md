# RECEIVE-01 · A single exchange trajectory with a measured return

Run `lake build TriOctagon.ReceiveFamily`. The theorem `TriOctagon.EmptyLaunch.Probe.recovery` in [ReceiveStocks](TriOctagon/ReceiveStocks.lean) proves the [same-trajectory episode certificate](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_CAPACITY_RECEIVING_RECOVERY/publication/v0.1/manuscript/theorem.tex#L31). The earlier [access theorem](STRONG_LAUNCH.md) supplies the first observation on that exact solution.

## Preparation

Start from the two-sided circle exchange and the empty carrier and receiver. The registered native input is (1, exp(iφ), 1) with 0 < φ ≤ 1/100, and yaw π/4. Use the energy coordinates of [the launch guide](STRONG_LAUNCH.md), with r = √m and d = √d_paper. In these coordinates k = κ/√β is the receiver coupling and n = η/α is the native coupling. The phase-independent rate ν obeys the access formula, kr = ν/3, and 0 < cd/(rν) ≤ 1/100. The reference angular speed is w = √(17/18) ν.

[ReceiveFamily](TriOctagon/ReceiveFamily.lean) proves the [finite parameter construction](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_CAPACITY_RECEIVING_RECOVERY/publication/v0.1/manuscript/regime.tex#L2) for every admitted geometry and positive speed, registration gains and storage scales. `Family.feasible` checks both coupling formulas at any ν ≥ 100cd/r. `Family.prepareProbe` then accepts any phase in the specified interval. `Family.preparation` identifies its unique path with the original empty preparation. All observation times and coefficients are fixed before the phase is chosen.

## How the reference enters

1. [LaunchTangent](TriOctagon/LaunchTangent.lean) uses the shifted native variable √2(X−a), with X the energy-coordinate native vector and a the balanced preparation. The external variable retains the original receiver and carrier norm. The extra factor √2 gives a skew tangent operator in this auxiliary space. `Setup.lift_eq` keeps the full nonlinear remainder. `Setup.rem_bound` bounds its norm by n‖K‖r/2 times the squared auxiliary norm.
2. [LaunchEigen](TriOctagon/LaunchEigen.lean) computes the [tangent map](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_CAPACITY_RECEIVING_RECOVERY/publication/v0.1/manuscript/tangent.tex#L3) from the registration. `Probe.link_rank` factors it through the difference of two native coordinates. `Probe.eigen` and `Probe.rate` give the squared tangent frequency 5ν²/6 along the launched direction. The rank-one statement applies to the tangent only.
3. [LaunchReference](TriOctagon/LaunchReference.lean) differentiates both the actual lifted state and the [whole reference](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_CAPACITY_RECEIVING_RECOVERY/publication/v0.1/manuscript/reference.tex#L22). The reference starts at the same state, including the stationary components. It omits propagation and the nonlinear remainder. Both terms enter the comparison against the actual evolution.
4. [ReceiveProfile](TriOctagon/ReceiveProfile.lean) supplies the normalized amplitude and frequency, checks the access condition, and bounds the propagation contribution. [ReceiveError](TriOctagon/ReceiveError.lean) proves the two differential work estimates and applies the uniform comparison lemma. At every angle from 0 to 2π the auxiliary error is strictly less than √(2C)/10, where C = α(1−cos φ).

## Reading the stocks

| Time | Proven observation |
| --- | --- |
| 1/ν | Combined carrier and receiver storage exceeds 1053C/4096. |
| π/w | Receiver storage exceeds C/4, carrier storage is less than C/100, and the receiver share exceeds 25/26. |
| 2π/w | External storage is below C/100. The receiver retains less than 1/25 of its own intermediate stock. |

The net gain of native storage at the last time exceeds 24/25 of the external stock at **each** earlier time, with separate denominators. The gain relative to π/w also exceeds 6C/25. These statements concern the original energy account. The auxiliary norm is used only in the proof.

This is a conditional continuous exchange result. It does not assert monotone recovery, an exact nonlinear period, a transported label, or a recovery route in the added WT delay model. Neither the coefficients nor the native discrete update are changed during the episode.
