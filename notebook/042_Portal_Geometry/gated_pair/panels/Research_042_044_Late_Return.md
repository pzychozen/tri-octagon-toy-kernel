# Can the clock send back what its two faces still remember?

**042 × 043 × 044 · Follow-up for Hilmir and Codex · Proposed isolated test**

Start at the 4,096-tick return with the ±1% norm message and all four accumulators clamped. The question is whether a fixed operation on the two outer faces can convert their surviving relative phase into an outgoing amplitude that a newly prepared inner pair can read.

## What the return study settled

- At 3° per update with centered sampling, one outward sample and one return sample were separated by 19 closed ticks. The fresh synchronized repeat recovered 1,024/1,024 signs. The original inner states were discarded.
- Erasing the outer collective angles left the short return intact. Holding the transmitted bounded norm fixed abolished readable return. At 4,096 closed ticks the outer relative phase remained readable under the controlled preparation, while the inner reader abstained on every sign.
- For clamped 042 faces, a separate common rotation of each face changes their relative angle but leaves both exported norms and proximities invariant. Reopening that same link cannot reveal a difference confined to those rotations. Changing the gate schedule alone cannot overcome this symmetry.

## First check the existing geometry

Look for an existing dual-tetrahedral operation that combines **complex amplitudes from both faces before taking power**. Document its actual inputs, phase convention and output. Two separate intensity measurements followed by subtraction lack the cross term. A 120° spatial rotation or a permutation of vertices alone does not supply a complex phase offset.

If no such operation exists, record that result. The following is an explicit candidate for an isolated comparison. It adds a joint measurement across the outer faces. No native change is requested.

## A three-angle measurement

Pair corresponding vertices in the established 6–1, 5–2, 3–4 order. Express both triads in the same complex convention used for the saved differential angle. Do not mirror the data a second time. Project each face onto its balanced mode.

    a = (z₆ + z₅ + z₃) / √3
    b = (z₁ + z₂ + z₄) / √3
    ω = exp(2πi/3)
    uₖ = (a + ωᵏ b) / √3      for k = 0, 1, 2
    Pₖ = |uₖ|²

The three intensities obey

    P₀ + P₁ + P₂ = |a|² + |b|²
    P₀ + ω P₁ + ω² P₂ = a conjugate(b)
    (√3/2)(P₁ − P₂) = |a| |b| sin D

Here D is the existing outer differential angle. A common rotation leaves all three readings unchanged. Reversing D exchanges P₁ and P₂ for fixed magnitudes. Adding the powers erases the phase dependence. A sign reversal of the phase need not mean reversal of the original message label. Calibrate on the actual prepared distribution.

**Illustration only.** For unit balanced amplitudes and phase offsets ±2.45 × 10⁻⁷ rad, P₀ agrees while P₁ and P₂ exchange 0.33333319 and 0.33333347. These are synthetic values. A numerical check of 12,288 synthetic inputs gave maximum absolute identity error below 5 × 10⁻¹⁵. This calculation tests the measurement, not an end-to-end return.

## The decisive test

1. **Read before transmission.** Save the actual outer states immediately before return at 16, 113 and 4,096 closed ticks. Compute the three powers. Verify the complex identity against the two current sums. Flag near-zero sums. Recovering D algebraically is a measurement check only.
2. **Make the minimal experimental change explicit.** For one return branch use the preselected amplitude q = |u₁| and the original bounded form ρ = q/(1+q). Broadcast this same scalar to both fresh inner faces, retaining their own gain calculations. Hold return proximity fixed at 1 in this comparison and include a matched original-norm broadcast. This isolates the readout change and the one-to-two routing. Keep the unmodified two-link return as a baseline. Do not send D, a sign, a fitted decision or the other trial’s state.
3. **Test causality.** Immediately before return, exchange only D between opposite-message outer preparations by counter-rotating the two whole triads equally and oppositely, preserving the mean bearing on a consistent local angle branch. Freeze every magnitude, internal relative angle, shell state and counter. Evaluate the reset inner pair with the same frozen reader. If the recovered message follows the exchanged phase, repeat with D erased, both links blocked separately, and a random common rotation. Run the same intervention through the unmodified portal.
4. **Measure what reaches the new inner state.** Use only its current differential phase at closure and after 256 independent ticks. Keep paired signs together in calibration and testing. Report correct, incorrect and unresolved counts, absolute margins, independent counter results and sensitivity to independent bearing errors and measurement noise. Keep the stronger short-delay norm return as a positive control.

If the powers distinguish the messages but the reset pair cannot, report the loss at the outgoing scalar or receiver stage. Even a successful comparison would establish a return through the specified joint measurement. The original clamped portal's blind direction would still stand.

**Source basis** · Supplied gated-pair return and mirrored-face READMEs and PORTAL_GATE.md. The proposal has not been run against the archived four-face states.
