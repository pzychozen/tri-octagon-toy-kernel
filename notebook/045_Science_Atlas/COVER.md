# Cycle cover · A growing mode that a particular disturbance cannot reach

[Instrument](../TriOcta_Lab/web/atlas-cover.js) · [Checks](../TriOcta_Lab/tests/atlas_cover.mjs) · [Paper A](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_A/publication/paper_A_publication.md#L237) · [Atlas supplement A](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/supplements/supplement_a_general_cycle_pullback/TRIOCTAGON_LANE1_SUPPLEMENT_A_GENERAL_CYCLE_PULLBACK_SOURCE_PACKET_v0.1.md#L205)

**Try Growing mode 6, Decaying mode 1, then Break symmetry.** The three trials use the same positive in-phase triad, the same initial perturbation norm 10⁻⁵, g = 0.3, λ = 0.5, ε = 0.05, and 110 updates. Only the spatial content of the imaginary disturbance changes. The historical scaled coefficients are k = (1, 1.2208964704604097, 6.35310346037241) from the [coefficient history](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/KERNEL_HISTORY_AND_COMPARISON/source/KERNEL_HISTORY_AND_COMPARISON_v0.1.md#L90).

| Initial direction | Final transverse distance | Last ratio of linearized norms |
| --- | ---: | ---: |
| Unit cosine 6 | 0.199070 | 1.09422645 |
| Unit cosine 1 | Below the 10⁻¹³ display threshold | 0.79163613 |
| Unit cosine 1 + 0.001 × unit cosine 6, normalized | 0.000201169 | Approaches the growing value |

The third trial first **shrinks by about 238 times**. It reaches 4.19318 × 10⁻⁸ at update 14 and ends about 20 times larger than its starting perturbation. A short observation window would miss the reversal. This is an independent finite-time control on a branch from Paper A. It uses no external drive, learning or feedback.

## Why the two directions differ

This deduction uses the [real coefficients and simultaneous phase convention](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/dynamics.py). With T the shift by three, F commutes with T. It also commutes with complex conjugation because the amplitude coefficients are real and conjugation negates phase differences modulo 2π. The harmonic sine is odd, and Arg₀(0) = 0 is compatible with conjugation. Thus the fixed set of conjugation followed by T² is invariant, including under the full nonlinear step.

An imaginary odd cosine added to a real three-periodic state satisfies zⱼ₊₆ = conjugate(zⱼ). In index space its real part repeats across the half-ring and its imaginary part changes sign. Consequently the **imaginary part has only odd Fourier bins**. Even bins in the real part are allowed. The growing imaginary mode 6 is excluded by this exact symmetry. The mixed disturbance breaks the condition at initialization. No projection or rule enforces the symmetry during evolution.

This identifies an exclusion mechanism for the chosen disturbance. It does not prove that every trajectory with the symmetry converges or that every symmetry-breaking perturbation grows. Initializing the two sectors independently with the same norm gives different futures. The maximum over time of ‖T²z − conjugate(z)‖ was below 10⁻¹⁴ for odd modes 1, 3 and 5 at δ = 10⁻⁵ and 0.02 in the branch tested. The raw residual is included in the JSON history.

## Exact lift and observer choices

The residue pullback P repeats the triad four times. Δ₁₂P = PΔ₃ and the nonlinear map with three-periodic k also commutes with P. Q = P/2 is an isometry for the linear comparison. Using Q in place of P for the nonlinear initial state changes the cubic term. The repeated space is the span of bins 0, 4, 8 in the unitary complex DFT. The real deck projectors in [§7.1](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_A/publication/paper_A_publication.md#L241) split the 24 real coordinates.

| Space | Fourier bins | Real dimension | Projector |
| --- | --- | ---: | --- |
| U₀ | 0, 4, 8 | 6 | E₀ = (I+T+T²+T³)/4 |
| U₂ | 2, 6, 10 | 6 | E₂ = (I−T+T²−T³)/4 |
| U₁₃ | 1, 3, 5, 7, 9, 11 | 12 | I−E₀−E₂ |

Real linearization can mix characters 1 and 3, hence the paired block. The chart shows total separation from an unperturbed ring. Block dots show the two normal norms every fifth step and at the end. The metric d⊥ = ‖(I−E₀)z‖ measures distance to the entire repeated space. An altered triad can therefore have nonzero trial distance and exactly zero transverse distance. Mode 4 is that control. The exact-repeat control follows the ring and a separately advanced triad. The maximum comparison error in the seven presets was below 10⁻¹³.

The observer prepares the reference by taking 256 triad updates from positive √k, and records the resulting one-step residual. Perturbations are normalized cosines. The 12-site ring runs freely alongside the control and triad. Only the three-site control calls the [atlas triad formula](../TriOcta_Lab/web/atlas-papers.js). A separate ring calculation uses both cyclic neighbors for each amplitude before simultaneous phase changes. The original kernel and Lab run state remain untouched.

## Local prediction

At a positive in-phase reference r with positive pre-sync successor v, the real and imaginary variations decouple. A radial variation h advances as h + ε(k−3r²)h + gΔh. For an imaginary variation set b = h + ε(k−r²)h + gΔh. Its successor is b + 3λv Δ(b/v) with elementwise division and multiplication. This is the derivative along the reference. At k = (1,1,1), r = 1 the cosine eigenvalue μ = −4 sin²(πk_mode/12) gives multipliers 1−2ε+gμ and (1+3λμ)(1+gμ).

At g = 0.2 and λ = 0.001, the late norm ratio for mode 1 approaches 0.9489192132. The growing mode 6 at g = 0.3 and λ = 0.5 gives 1.0942264506. Both agree with [Paper A §7.4](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_A/publication/paper_A_publication.md#L279) for the respective dominant normal radii. The observed ratios use one disturbance direction each. They do not compute the full spectrum or repeat §8's stroboscopic Floquet fits. Log plots suppress magnitudes below 10⁻¹³ and linear estimates larger than the initial ring norm. Exported JSON keeps the raw values. No quantitative accuracy is claimed below the display threshold.

## Exceptional case and test scope

For all positive M,d the Laplacian intertwining holds exactly when d divides M. With d ≤ M, invariance of the image permits one more pair. At (3,2), (a,b,a) maps to (b−a,2a−2b,b−a) by reflection symmetry. Its induced first row (−1,1) differs from the doubled two-cycle row (−2,2). This gives an invariant image without a covering. If d > M the image is the whole target space. The observer uses only the genuine four-sheeted 12 → 3 cover. The 12-site algebra alone implies no identity with the 72-component branching evolution.

From `TriOcta_Lab` in Command Prompt after activating `torment` run `node tests\atlas_cover.mjs`. The checks cover all 576 positive size pairs through 24 by direct incidence, the P/Q distinction, a zero-containing lift, arbitrary complex DFTs against deck projections, centered differences for both derivatives, 144 unit-branch controls and the perturbation comparisons above.
