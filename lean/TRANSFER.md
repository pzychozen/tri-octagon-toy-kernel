# Earlier debit, later credit and recovery on the same path

Build `lake build TriOctagon.ActualCredit`. The [strong empty launch](STRONG_LAUNCH.md) supplies the unique continuous exchange solution. There is no intervening native step or reset.

## Reading the parameters

`TriOctagon.EmptyLaunch.Dial` holds that setup and two positive parameters ω,κ with ωκ = rk. The paper uses κ = η_R and ω = r/√β_R, where r² is the paired profile weight and k = η_R/√β_R. The drive F at any time uses the scaled native vector, so F = αf in the paper's notation. The product nF reproduces the physical forcing η_N f. The comparison angle s corresponds to t(s) = s/(ωκ).

[LaunchDebit](TriOctagon/LaunchDebit.lean) proves `Setup.nonzero` for all yaw angles and the specified coherent preparation with α > 0, positive registration gain product, and 0 < φ < π/12. The following statements apply to every empty launch with nonzero initial drive.

[TransferFlow](TriOctagon/TransferFlow.lean) proves the differential equations for the explicit reference and constructs `Dial.path`. In external energy coordinates the reference is

\[
\frac{\sin s}{\omega} I F(0)
   + \frac{r}{\omega}(1-\cos s)\,\operatorname{setLoad} F(0).
\]

I injects the tent pair into pressure. The reference omits propagation, whose derivative on the injected term is bounded using the actual tents. The live solution retains propagation and nonlinear feedback. In particular the residual, Jacobian, skew cancellation and measured output bounds in [the angular comparison](EPISODES.md) follow from the trajectory.

## Two thresholds

* [CREDIT-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SAME_TRAJECTORY_NATIVE_CREDIT/publication/v0.1/manuscript/theorem.tex#L23) uses `Dial.crit`, the finite threshold of `TransferWindow.critical` with depth r²‖F(0)‖²/ω. [ActualCredit](TriOctagon/ActualCredit.lean) proves `Dial.credit`. On a sufficiently early positive interval the native debit, receiver storage and receiver power are all positive. The proof obtains the slope of the measured signal at zero. The mean value theorem tests the evolving receiver against its current signal, using the common positive initial direction. This argument proves the signs without assuming high-order Taylor expansions. At 3π/(2ωκ) total native power is strictly negative. A positive-width interval satisfies the stated upper bound on power and lower bound on recovered native stock.
* [CAP-03](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECOVERABLE_TRANSFER_AND_PROJECTION_CAPACITY/publication/v0.1/manuscript/transfer.tex#L46) uses the error part of the sufficient threshold, `Dial.cert q` for 0 < q ≤ 1/5. [TransferStock](TriOctagon/TransferStock.lean) identifies the measured slots with the actual receiver and combined external stocks in `Dial.measured`. Theorem `Dial.transfer` proves that the receiver share at π and the net native recovery from π to 2π are each at least 80/81 of the external stock at π. The final receiver stock is at most 1/81 of its own intermediate stock. The ratio result holds without imposing the separate credit threshold. Taking both thresholds recovers both conclusions.

For comparison with the printed constants, the angular parameters are u = r/ω, y = r, J = n²‖K‖²‖x‖²/(2ω), M = ‖K‖‖x‖²/2 and a = cd‖F(0)‖/ω², with d the derivative norm. `TransferWindow.coefficients` supplies the algebraic conversion. The common α factors cancel in the relative bounds. Neither result asserts monotonic recovery, a nonlinear period, or transport of individually labelled energy.
