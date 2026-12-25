# The last update of the Paper G entrance

[Paper G, repaired M3](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex#L286) · [Accepted M3 data](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/evidence/branch/submitted/sources/m3_accepted_support.json) · [Direct endpoint proof](STRIP.md)

Run `lake build TriOctagon.EntranceReceipt` here. G-03 is **partial**. Lean proves the critical step from index 300 to 301, then convergence of the native orbit. The remaining propagation premise is the nonzero gauge anchor and membership of the projected normalized state at index 300 in the exact saved `qbox`. The accepted M2 host and eigenvalue enclosures enter through `StripCase.Seed`.

## Actual recurrence

[EntranceReadout](TriOctagon/EntranceReadout.lean) uses the exact Fourier vector `Magnetic.input` of squared norm three. `initial_step` computes the first native update as multiplication of each coordinate by \(2/5+(k_i-1)/20\). All three prestages are nonzero and the harmonic-three kick vanishes. `initial_gauge` proves the imaginary anchor is positive at indices 0 and 1. This checks the selected normalization and the initial step. Updates from 1 to 300 remain to be enclosed.

[EntranceBox](TriOctagon/EntranceBox.lean) transcribes `values.exact_receipts.qbox` with common denominator \(2^{273}\). Its reflection belongs to a weighted rectangle around the unique exchanged root built in the endpoint proof. The weights are \((39,40,45,22,100)\) and the initial scalar radius is \(13/10^8\). Lean proves this entire rectangle lies strictly inside the original `Up`.

[EntranceSlope](TriOctagon/EntranceSlope.lean) derives a new contraction bound for \(H\widehat F\) by applying the coordinate mean value inequality to the verified Jacobian intervals. Each step multiplies the scalar radius by at most \(39/40\). `last_update` uses reflection equivariance to prove that every point of the saved index-300 box is sent into the interior of `Up` by the actual quotient map. The earlier outer-image inference plays no role.

[EntranceTail](TriOctagon/EntranceTail.lean) tracks the anchor and gauge under the native step. `tail` gives geometric decay at successive pairs. `capture` derives the two native limits at indices \(301+2n\) and \(302+2n\) with one constant phase. `EntranceReadout.repaired` specializes this to the Fourier preparation. `flips` proves positive \(W_x,W_y\) and negative \(\Gamma\) on the first limiting state and opposite signs on its partner under the same arbitrary unit rotation. The existing `Alternating.reflected` transports both limits to the conjugate preparation.

## Separate arithmetic checks

[EntranceReceipt](TriOctagon/EntranceReceipt.lean) compares transcribed rational endpoints. `contained` checks `q301`, `Zw` and `Kr` against `Up`. `fraction` bounds the recorded index-301 displacement by 0.014584 of each original weight. `weighted_rows` identifies the fourth recorded row as largest and checks the reported bound below 4789/5000. `margins` checks the strict 0.000000463 self-inclusion margin and fifth-coordinate gap above 0.8743.

These receipt checks do not establish how the original enclosures or weighted rows were computed. The independent contraction uses its own smaller region and weights. The original full-`Up` Lipschitz certificate, exact propagation into the saved `q301` enclosure and earliest entry are outside this result.
