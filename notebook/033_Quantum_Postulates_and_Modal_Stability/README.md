# 033 · What survives when the alternating signal is averaged?

[Notebook](../START_HERE.md) · [Coherence–Selection Dynamics](quantum_postulates-1.pdf) · [Modal Structure and Stability](<Modal Structure and Stability in an SRG-Inspired-1.pdf>) · [Derivation and paper notes](checks.md) · [Measured errors](pair_errors.csv) · [Selected pairs](selected_pairs.csv)

Both papers are dated 16 January 2026. I found a direct connection between the first paper’s dephasing example, the triad’s graph reflection and the two optical probes in [SIMS](../TriOcta_Lab/SIMS.md). The second paper gives another way for alternation to occur, this time in a scalar mode coupled to memory. The comparison below is a new notebook calculation. It leaves the lab and the accepted reference unchanged.

## One frame predicts the average of two

Seed 24 at g = 0.6668 and ε = 0.0002 still alternates strongly after its velocity window closes. At 550 nm and y = 0, the two faces at x = 1.5 receive equal power. They rise and fall together. Their difference hides all that motion.

A different comparison asks how much power survives when the observer loses sensitivity to interference **between the common part of the triad and its transverse part**. Keep both parts and the internal structure of the transverse plane. Remove only the cross terms between them.

For the isolated graph update at g = ⅔, this gives exactly the average power over the current and next sample. At x = 1.5 we can calculate it from three current readings alone. Let p₁ be channel 1’s intensity share, c the center power and I the face power at x = 1.5.

    Projected power = (4 p₁ + 6 I − c) / 9

The full TORMENT step also includes the onsite contribution and phase update. The archived g values differ slightly from ⅔. These give us a real test of the approximation.

| Last two samples | Power at #1998 | Power at #1999 | From #1998 alone | Recorded pair mean |
|---|---:|---:|---:|---:|
| [Seed 24](../032_Plasticity_and_Stability/seed24_probe.csv) | 7.9423% | 67.4608% | 37.6874% | 37.7016% |
| [Seed 62](../032_Plasticity_and_Stability/seed62_probe.csv) | 27.9655% | 0.8162% | 14.3912% | 14.3909% |
| [Seed 308](../032_Plasticity_and_Stability/seed308_exception.csv) | 25.1806% | 9.3088% | 17.2466% | 17.2447% |

Across all **5,997 adjacent pairs** in these three existing records, the worst absolute error in the pair mean was **0.06636 percentage points**. No coefficients were fitted. The pairs overlap. The examples were selected in notebook 032 for different velocity behavior. They provide a focused check rather than a statistical estimate for the whole archive.

The probe at x = 1 provides a control. Both face vectors lie entirely in the transverse plane. Suppressing only common–transverse interference leaves their powers unchanged at each fixed input. Erasing all off-diagonal terms in the original channel basis would instead give ⅓ on every equally weighted face. The choice of what the observer forgets matters.

## A second connection at the velocity crossing

The isolated graph step reverses the transverse amplitude. Its normalized overlap with the original state is 2c − 1. When c = ½ that overlap vanishes. At the very same value, the two sectors have equal weight, and the loss of purity under sector dephasing is maximal. This follows from the same split used in [032](../032_Plasticity_and_Stability/checks.md).

For seed 24, c moves from 0.499806 to 0.500307 across the final hit at #1006. The identity singles out a useful place to inspect. It does not predict every last hit or force the maximum of any one detector. Seed 308 still has a large Z contribution.

## Two routes to alternation

The [modal paper, pp. 4–8](<Modal Structure and Stability in an SRG-Inspired-1.pdf#page=4>) studies a real state and a filtered memory. For a real spatial eigenvalue a, the modal discriminant is (a − ρ)² + 4γ(1 − ρ). The proposed golden memory ratio γ/(1 − ρ) = φ is positive, so the two roots are real. A negative root can still flip a sign every step.

A useful test case is ρ = ½, a = −½ and γ = φ/2. Then **K² = (φ/2)² I**. Every nonzero modal vector returns to its original direction after two linear steps while its magnitude falls to 65.45% of the starting value. Some vectors remain on an eigenline throughout. The graph reflection instead has square I. The shared two-step behavior is exact in these controls, with different amplitude laws.

The [first paper, pp. 18–20](quantum_postulates-1.pdf#page=18) applies the same self-similar equation to another variable, the slope r = dτ/dt of two time parameters. It controls the continuous envelope relative to the rotation. Assigning r = φ to a contracting isotropic mode leaves only exp(−2πφ) ≈ 0.00003844 of its starting amplitude after a turn. The two choices of φ have very different signatures. Nothing in the two papers identifies either ratio with the lab’s Z parameter or the triad’s intensity.

## What I would add to the clock

1. **First choice · interference in SIMS → Optics.** Compare the raw power, the single-frame projection and the measured two-sample mean. Show the residual and the x = 1 control. A slider could retain any fraction of common–transverse interference. Keep normalized powers and raw intensity separately available.
2. **Second choice · a separate modal experiment.** Compare a real sign flip, a complex pair and the golden memory example. Show the two-step return and amplitude factor alongside the eigenvalues. Preserve the existing six-state replay and the TORMENT recurrence.
3. **Keep the interpretation explicit.** Averaging two observed powers gives an exact algebraic model of a particular dephasing operation on the reflection control. It supplies no evidence of an environmental mechanism or a selected quantum measurement outcome. This analysis also needs no new physical clock.

[Check the equations and proposed corrections](checks.md) before adopting either addition.
