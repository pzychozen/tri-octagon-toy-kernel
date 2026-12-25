# 035 · Derivations and suggested paper edits

[Review](README.md) · [Paper 1](Time_induced_symmetry_1.pdf) · [Paper 2](Continuous_time_2.pdf) · [Original figures](figures/)

These are later notebook calculations. Preserve both January manuscripts and the original plots as supplied.

## What the 19 images establish

| Group | Supplied plots | Reading |
| --- | --- | --- |
| Radial validation | [Force](figures/F%28r%29_C_r2.png), [invariants](figures/relative%20error%20of%20invariants.png), [first derivative](figures/relative_error.png), [stencil comparison](figures/relative_error_vs_r%28U=C_r%29.png), [RMS](figures/convergence%20study%20%28RMS%29.png), [maximum](figures/convergence_study%28MAX%29.png) | Ur and Fr² are constant for fixed E and ρ. Interior fits are 1.89 and 3.71 for RMS, 1.80 and 3.60 for maxima. These check radial differentiation. The phase recursion contains no numerical radial derivative. |
| Autonomous | [E](figures/stabilizing_dynamics_mirrored_initial_cond.png), [U](figures/stabilizing_dynamics_U%28t%29.png), [separation](figures/symmetry_separationD%28t%29_log_scale.png) | The mirrored perturbations contract in these traces. For E near zero and fixed ρ, the two-state step has determinant γ and trace 1 + γ − η(1−ρ)/r. Local decay requires 0 < η(1−ρ)/r < 2(1+γ) for 0 < γ < 1. |
| Unpinned coupling | [Drift](figures/drift_vs_nu%28mu=0%29.png), [sine drift](figures/drift_vs_nu%28sin%20coupling_mu=0%29.png), [separation](figures/symmetry%20separation%20vs%20couplling%20mu=0.png), [sine separation](figures/symmetry_separation_vs_coupling%28rho%20updates%20uses%20sin%28E%29%20mu=0.png) | An absolute change in ρ and separation between the E traces measure different effects. A plateau near 0.382 is consistent with using all of 1 − ρ₀. The images alone do not specify every update. |
| External tangent drive | [Flat map](figures/gain_heatmap.png), [A = 0 trace](figures/separation_trace.png) | The map shows log gain near zero. The trace decays. Its A = 0 label and curve match the image embedded under the high-gain caption on paper 1 p. 15. |
| State-dependent phase | [Refined map](figures/refined_phase_warp_gain_map.png), [contours](figures/gain_contours.png), [boundaries](figures/extracted_symmetry_break_boundaries.png), [burst](figures/delta_p%28t%29_kappa_omega_gain.png) | The frequency spacing matters. The peak trace covers only a small part of the displayed 12,000 updates. The reconstructed pair becomes exactly equal at step 102. |

For U = C/r, the signed interior relative errors in −dU/dr are exactly h²/(r² − h²) for the three-point rule and −4h⁴/[(r² − h²)(r² − 4h²)] for the five-point rule, before rounding. They follow by evaluating the centered difference and combining the h and 2h estimates. Boundary stencils have different errors. This leaves temporal feedback and clipping to be checked independently.

## Reconstructing the grid

Paper 1 pp. 10–14 gives the recurrence and bounds. The figure has 24 rows and 24 columns. I inferred the following nodes from its cell count, the log-frequency boundary plot, and the rounded maximum in the supplied burst title. The indices i and j start at zero.

    κᵢ = 1.5 + 4.5i/23
    ωⱼ = 0.03 (0.2/0.03)^(j/23)
    ρ₀ = 0.618 ± 10⁻⁶,     ρ* = 0.618 for both trajectories
    φₜ = ωt + κ tan(ρₜ − ρ*)
    S(φ) = sin(E₀ + A sin φ)
    ρₜ₊₁ = clip[ρₜ + ν(1−ρₜ)S(φₜ), 0, 1]

The force label C = 0.3706145 would give the small positive solution E ≈ 0.244761999 from (1−0.618)cos E = C. It does not establish that the radial check and the drive took exactly the same input. I chose 0.24476 for the replay because it reconstructs the peak title and map well. The earlier [004 value 0.244729](../004_Reciprocal_Asymmetry/REVIEW.md) gives 1,577.54× at this grid point. The radial estimate gives 1,192.55×. No unique historical identity follows from their proximity.

The image comparison uses the center RGB value in each original cell and the 256-entry Viridis palette. Predicted colors use min-to-max normalization of log₁₀G. These comparisons check visual consistency, not full-precision numerical equality. Plot the geometric ω grid using its true cell edges or a log axis. Displaying equal-width columns with a linear extent places the brightest cell near 0.161 even though its inferred frequency is 0.132410.

| Gain threshold | 24 κ values, fit Cωᵖ | Contributing frequencies | 1,473 κ values, fit Cωᵖ | Contributing frequencies |
| ---: | --- | ---: | --- | ---: |
| 10 | 7.4463 ω^0.32913 | 24 | 7.4958 ω^0.34591 | 24 |
| 30 | 9.1089 ω^0.41834 | 18 | 7.6736 ω^0.34956 | 24 |
| 100 | 9.4532 ω^0.43090 | 13 | 7.7309 ω^0.35062 | 24 |

I fitted log κ against log ω over frequencies with a threshold crossing. The coarse fits condition on different subsets. The refined exponents move closer together. Even the finer curve has a shallow low-frequency dip. Treat these as descriptive finite-grid fits. No asymptotic power law follows. The 80-digit check follows the four winning samples only. The full maps use binary64.

## A bound for the shared-clock control

For a prescribed common sequence φₜ, let yₜ = 1 − ρₜ. Under Eq. 18 and 0 < ν < 1,

    yₜ₊₁ = min(1, aₜ yₜ),        aₜ = 1 − ν S(φₜ) > 0.

For the larger and smaller initial y, the ratio y_small / y_large cannot decrease. Multiplication preserves it and clipping the larger value can only increase it. Since y_large ≤ 1,

    D(t) = y_large(t) [1 − y_small(t)/y_large(t)]
         ≤ 1 − y_small(0)/y_large(0)
         = 2δ / (1 − ρ₀ + δ).

Thus **G ≤ 1/(1 − ρ₀ + δ) = 2.6177942** for any shared drive under this update, using ρ₀ for the unperturbed midpoint. Shared replay reached 2.612619. This proof does not require contraction at every step, a particular waveform, or a bound on its frequency. It applies to Eq. 18 specifically. The additive Eq. 15 and damped E dynamics are separate experiments.

At fixed φ, the local multiplier 1 − νS can exceed one. Under the phase offset, the unclipped multiplier gains another term,

    Jₜ = 1 − νS(φₜ) + ν(1−ρₜ) S′(φₜ) κ sec²(ρₜ−ρ*).

The product through step 72 on the central trajectory is 1,211.76245. The finite pair yields 1,211.77808, tending toward that derivative under δ refinement. The first clip is at step 102, so no derivative of the clip is used to explain that peak. All 17 original-grid samples reaching 100× did so before a first lower clip or without a lower clip. The 1,473-row maximum instead occurs after a first clip. The two kinds should be labeled separately.

## Two phase laws in paper 1

Let W(ρ) = tan(ρ − ρ*). For Eq. 16,

    φₜ₊₁ − φₜ = ω + κ [ W(ρₜ₊₁) − W(ρₜ) ]
    Δφₜ = κ [ W(ρₜ⁺) − W(ρₜ⁻) ].

For Eq. 29 with unit step,

    φₜ₊₁ − φₜ = ω + κ W(ρₜ)
    Δφₜ = Δφ₀ + κ Σⱼ₌₀ᵗ⁻¹ [ W(ρⱼ⁺) − W(ρⱼ⁻) ].

The first uses the present state as an offset. The second stores past increments. A differential limit of the offset law would contain κW′(ρ)ρ̇. Paper 2 instead uses a phase rate ω + κW(ρ). A consistent small-step discretization of that rate multiplies both terms by the time step.

Within ρ ∈ [0,1] and ρ* = 0.618, |tan(ρ−ρ*)| ≤ tan(0.618) ≈ 0.711 and sec² ≤ 1.506. The cap of 20 never engages in the offset scan. This observation does not apply to tan(ωt) in the separate external forcing experiment. At the reconstructed maximum the first negative central phase increment starts at step 89. A signed phase coordinate can reverse, whereas a strictly increasing internal time parameter would require positivity.

## An exact interior invariant

Paper 2 pp. 3 and 6 sets g(ρ) = ω + κW(ρ), φ̇ = g(ρ), ρ̇ = ν(1−ρ)S(φ). On the smooth interior with unwrapped phase, introduce u = −log(1−ρ). Then

    u̇ = ν S(φ),                       φ̇ = g(1−exp(−u))
    H(ρ,φ) = ∫ g(s)/(1−s) ds − ν ∫ S(ψ) dψ
    dH/dt = g(ρ) νS(φ) − νS(φ)g(ρ) = 0.

In (u,φ) the divergence is zero. In the original (ρ,φ) variables the trace of the Jacobian is −νS(φ) = d log(1−ρ)/dt, giving exactly

    det Φ(t) = (1−ρ(t))/(1−ρ(0))

for the fundamental matrix initialized at I. A nonstationary periodic orbit returning to the same state on the cylinder therefore has one multiplier 1 along its tangent and determinant 1. Its other multiplier is also 1. Shear and large transient gains are still possible. An equilibrium saddle can have a positive exponent. A periodic surrogate obtained by freezing ρ and replacing φ by ωt has to be evaluated on its own terms.

Using the paper’s Bessel identity, H changes by −2πν sin(E₀)J₀(A) under φ → φ + 2π at fixed ρ. Keeping phase unwrapped matters when this is nonzero. At equal phase on a branch with g ≠ 0, the derivative of the return from one specified phase to another is

    ∂ρ₁/∂ρ₀ = [g(ρ₀)/(1−ρ₀)] / [g(ρ₁)/(1−ρ₁)].

This gives a useful comparison between separation at equal elapsed time and separation at equal phase. Near a clock stall the phase coordinate itself becomes a poor parameter. At exactly zero velocity this derivative formula should not be used.

**Numerical check.** I used α = 2, x₀ = 0.618 in the normalized tanh warp, A = 1 and the inferred discrete peak parameters as an illustrative parameter choice. Two paths over 120 time units started at (0.618, 0) and (ρc + 0.04, φcenter). Both remained in the interior. Independently evaluating H by quadrature at integer times gave maximum drift below 5.2 × 10⁻¹⁴. The determinant identity held within 7.1 × 10⁻¹³ at spacing 0.1. The sampled paired gains were about 1.78 and 10.62. These tests are new. The 19 supplied images do not document a separate continuous-time sweep or integrator configuration.

## A linear threshold with a precise meaning

For the chosen W = tanh(α(ρ−ρ*))/tanh α, positive ω, κ and 0 < ρ* < 1, a zero of g first reaches ρ = 0 at

    κstall = ω tanh α / tanh(αρ*).

This is an exact linear relation for the **existence of a clock stall**. It gives neither a gain threshold for particular initial data nor a proof of a positive generic Lyapunov exponent. Above it the zero occurs at

    ρc = ρ* − atanh[(ω/κ)tanh α]/α.

At a simultaneous zero of S and g, J has zero diagonal. Its squared eigenvalue is ν(1−ρc)S′(φc) κW′(ρc). With A = 1 and this E₀, the stationary phases are −arcsin E₀ and π + arcsin E₀ modulo 2π. The first gives a saddle. The second gives a local minimum of H and a center. The two rates have common magnitude σ ≈ 0.55383095.

The sampled linear map exp(hJ) has determinant one. Write q = tr(exp(hJ))/2. Then q = cos(σh) at the center and cosh(σh) at the saddle. Both give the polynomial z² − 2qz + 1 from [034](../034_Three_Way_Dual_Scan/checks.md). In the Scan convention take B_lock = (A_lock + 1)q. This construction maps the local spectrum into the existing display. Neither A_lock nor the sampling interval is determined by the original kernel. The singular lock cases q = ±1 remain excluded in the quartic.

## Suggested corrections before a new edition

**Paper 1**

- Pages 7–8. With t = 0 included, peak gain is at least one. A decaying pair can have G = 1. Report final gain or a tail statistic separately. For D = 100δ, the normalized gain is 50. Symmetric initial perturbations alone do not specify a symmetry of the update. Define “breaking” operationally as exceeding a declared amplification threshold.
- Pages 10–15. Give E₀, both grid arrays and unrounded peak coordinates. Replace the unresolved figure pointer on p. 12. Figure 2 currently contains the A = 0 decay control. Retain that control with its own caption and add the supplied peak trace with an early-time zoom. Report clipping and zero gaps explicitly.
- Pages 18–24. Replace the two unresolved source placeholders. Separate Eqs. 16 and 29. The Lipschitz bound in Eq. 52 gives an upper bound after summation. In Eq. 53 a large sum of absolute contributions cannot ensure a large signed sum because contributions can cancel. Add a sign or alignment premise, or track the actual signed accumulation.

**Paper 2**

- Pages 3–8. The lower boundary is not automatically invariant. At ρ = 0, negative S sends the vector field outside the stated interval. Specify an interior stopping condition or a boundary rule. A clipped or reflected model needs its own variational analysis. Phase velocity can vanish or reverse. For uniform fast-phase averaging check the size of κW relative to ω along the orbit.
- Pages 4–10. Separate peak paired gain, finite-time tangent growth, growth in a periodically frozen approximation and asymptotic growth on the true orbit. The RMS and absolute-value balances omit sign correlations. Label them estimates until a sufficient bound is established. For κ = 0 a neutral phase direction survives even if the state coordinate contracts.
- Pages 14–15. With the constant Fourier coefficient written as ã₀ rather than ã₀/2, Eq. 64 needs p₁ = ã₀ + ã₂/2. Equation 68 already includes the full constant contribution.
- Pages 17–19. With [J₁,J₂] = J₁J₂ − J₂J₁, Jᵢ = [[aᵢ,bᵢ],[c,0]] and constant c, the correct commutator is

      [ c(b₁−b₂)       a₁b₂−a₂b₁ ]
      [ c(a₂−a₁)       c(b₂−b₁)   ].

  For c = 0, choose (a₁,b₁) = (1,0) and (a₂,b₂) = (0,1). The upper-right entry is 1. For b ≡ 0 and c ≠ 0 the lower-left entry can survive. The triangular systems still have diagonal multipliers exp(∫a) and 1. That conclusion needs no commutation claim. Equation 80 also omits the first-order lower-left term from Eq. 75 when forming the combined generator. Revisit Eqs. 76–80 and replace the commutator lemma before using them as a growth proof.
