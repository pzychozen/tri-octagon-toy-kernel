# Desktop research · Three observations the clock can separate

**The six-site ring has a short interval of real phase multipliers between two regions with a complex pair.** A diagonal scalar map also has a genuine reciprocal two-cycle at small positive parameter values. In continuous chiral exchange the prepared signed coordinate takes two circuits to return, while its squared readout needs only one. These results concern three different mathematical systems.

[Instrument code](../TriOcta_Lab/web/atlas-desktop.js) · [Independent checks](../TriOcta_Lab/tests/atlas_desktop.mjs) · [Related TURN review](CAPTURE_REVIEW.md) · [File inventory](inventory.csv) · [Archive members](archive_members.csv)

## What the four collections contain

I read the six primary PDFs and checked the companion mathematics, archive membership, selected evidence records and corresponding manuscript sources. The local folders contain 269 files with 250 distinct byte sequences. The two archives add 318 member records, all with standalone matches. Archive and source counts include repeated copies. The comparison uses the four requested repository directories at [83a7c0f5](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7).

| Collection | Source and duplication | Where it appears |
|---|---|---|
| [1](C:/Users/Notandi/Desktop/Research/1) | Both PDFs match SRG_REDISCOVERY. The Zenodo metadata describes one paired edition. | A selectable start for **Reciprocal shells** and independent arithmetic checks |
| [2](C:/Users/Notandi/Desktop/Research/2) | The PDF and all 59 supplement files match Git objects under [Native Response Geometry](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY). The supplement includes nine TeX files and a 45-entry claim ledger. | **Six-ring response** |
| [3](C:/Users/Notandi/Desktop/Research/3) | The map PDF matches the historical H4 source under [Three-Way reconstruction](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/three_way_reconstruction). The chirality paper has no byte-identical match among the four roots. | **Reciprocal shells**, using the printed plus sign |
| [4](C:/Users/Notandi/Desktop/Research/4) | All 259 archive members match the expanded local tree. The top PDF matches both expanded PDF copies. The bundle reuses earlier sources on exchange, capacity and transport. | **Signed periods**, restricted to the continuous prepared family |

These are offline observers. They read no trajectory, modify no kernel coefficients and install no memory mechanism. Checks used new code with the supplied papers and data. No archived program was executed and no Lean build was attempted.

## 2 · A window of real phase multipliers

[Native Response Geometry](C:/Users/Notandi/Desktop/Research/2/Native_Response_Geometry_v0.1-1.pdf), §§2–10, treats a cyclic family with a three-site cell. The three-channel prestage and harmonic-three kick correspond to the [lab core](../TriOcta_Lab/kernel_torment/core.py) with zero additive drive and noise. The larger rings are a mathematical extension. For equal positive radii the radial and phase multipliers are 1 − 2εk − gh and (1 − gh)(1 − 3λh), with h = 4 sin²(πm/N). At N = 3 this recovers h = 0,3,3. The graph half-turn alone does not determine either complete multiplier.

On a positive unequal fixed branch the phase prestage P balances with weights rᵢ². The ordered product J = (I + 3λΔ)P can lose diagonal balance. A general symmetric positive-definite metric G satisfying GJ = JᵀG exists precisely for real diagonalizable J with real spectrum. A real repeated root requires a separate check.

**Try Square zero, Real split, then Pair returns.** The fixture in Theorem 10.1 uses r = (1−τ,1,1+τ), g = (1−τ²)/4, ε = 1/20 and kᵢ = rᵢ² − (g/ε)(Δr)ᵢ/rᵢ. The wells change with τ to keep the state fixed. The six-ring contains a second sector where the two cells take opposite perturbations. At 3λ = 1 its response is

    J(−1) = τ²/4 · (1,−1,1)ᵀ (1+τ,2,1−τ).

The factors have zero dot product. Thus the block is nonzero, rank one and square zero. A zero eigenvalue list alone would miss the first response.

### Additional calculation for the observer

The paper proves the split near zero detuning. To resolve a wider interval without cancellation, write 3λ = 1 + uτ⁴, ξ = τ⁴w and v = τ². Substitution into the exact §10 characteristic polynomial gives w³ − T w² + B w − D with

    T = −3u/2
    B = −3u[8 + u(10v² + v − 3)]/16
    D = u²(4v²u + 3)(9 − v)/16.

Expanding its discriminant gives (27/1024)u³ p(u), where

    p(u) = 512 + A₁u + A₂u² + A₃u³
    A₁ = 1884v² + 552v − 708
    A₂ = 2304v⁴ + 1464v³ − 2052v² + 240v − 36
    A₃ = 936v⁶ + 972v⁵ − 1482v⁴ + 329v³ − 60v² + 9v.

For 0.001 ≤ τ ≤ 0.05 we have 0 < v ≤ 1/400. Bounding each term gives −708 ≤ A₁ < −706, −37 < A₂ < −35 and |A₃| < 0.024. Hence p′(u) < −706 + 74 + 0.072 < 0 on [−1,1]. Since p(½) > 0 and p(1) < 0, **there is exactly one further crossing** u* in (½,1). Independent integer arithmetic built the two phase stages directly, with no reduced coefficient inputs. At τ = 0.001 its exact discriminant signs bracket u* strictly between 0.698365 and 0.698366. The corresponding shift in 3λ is about 6.98 × 10⁻¹³.

| Scaled detuning | Antiperiodic block | Consequence for the six-ring phase response |
|---|---|---|
| −1 ≤ u < 0 | Complex pair | No positive-definite symmetrizer |
| u = 0 | Nonzero, square zero | No positive-definite symmetrizer |
| 0 < u < u* | Three distinct real roots | A positive-definite metric exists. Three distinct radii rule out diagonal balance. |
| u = u* | Defective double root | No positive-definite symmetrizer |
| u* < u ≤ 1 | Complex pair again | No positive-definite symmetrizer |

At the second crossing, the discriminant has a simple zero. This settles the extra Jordan check. For roots ρ,ρ,σ the coefficient gradient of the discriminant in (T,B,D) is 4(ρ−σ)³(ρ²,−ρ,1). Thus ρ ≠ σ and the derivative in u of the characteristic polynomial at fixed w = ρ is nonzero. A semisimple double eigenvalue would make ρI − J(−1)/τ⁴ rank one. Then every cofactor would vanish, forcing the determinant derivative to be zero. This contradiction establishes a size-two Jordan block. The rounded slider value is only an approximation to the crossing.

The other block consists of the common mode 1 and the two roots −(1 + 3uτ⁴/2)(1 ± τ√(3 + 6τ²))/2. They stay distinct and real throughout. A further change occurs for N = 9,12,… on this same repeated background. The §9 obstruction 3λg[3λ(1+3g)−g] times the three radius differences is nonzero, and the larger rings admit a cell angle with nonzero sine. The six-site real window therefore cannot be generalized to every length. None of these spectral statements by itself establishes a nonlinear instability, traveling wave or physical inner product.

**Readout limit.** Sections 11–13 also explain why the lab should retain the signed state. Several allowed vector readouts exist. For a nonzero prestage on each channel, the complex coherence matrix and real Gram matrix each close under their own update, with different information loss. If a prestage is zero, the prescribed phase at zero matters. At ε = g = 0, λ = 0.1, the states (1,−1,0) and its common π/6 rotation have identical initial Grams. Their next real (1,2) entries are −1 and −cos(0.2). No zero handling was altered.

## 1 and 3 · The pair, its hinge and an alternating branch

[SRG Multiplication Geometry](C:/Users/Notandi/Desktop/Research/1/SRG_MULTIPLICATION_MASS_SHELL_v0.1-1.pdf), §§3–7, gives the positive-pair correspondence R = (a+b)/2, X = (a−b)/2, H² = ab = R²−X². The normalized point (X/R,H/R) retains only the ratio. In [Contribution Geometry](C:/Users/Notandi/Desktop/Research/1/SRG_CONTRIBUTION_GEOMETRY_v0.1.pdf), §§2–7, a and b instead represent adjacent weighted summands from the decimal polynomial product of π, e, φ and γ = ζ(3)/(πeφ). A depth is an index in this representation. The paper's mass-shell correspondence is conditional on additional dimensional assignments.

**Try Alternating and move the integer carry from 1 to 2.** At two decimal places the early pair is (0.48,0.472). Including γ’s third decimal gives (0.48,0.508), reversing the ordering. Nonnegative depth indices make this latter pair permanent for every longer input prefix. Direct convolution from 64-place truncations reproduces the next contributions 0.1704, 0.03429, 0.007953. For k ≥ 7 the bound 9⁴ binom(k+3,3) 10⁻ᵏ decreases from 0.078732, certifying the unique largest raw layer at k = 3.

- The isolated integer carry q makes a = (48+q)/100 and b = (508−10q)/1000. All 51 choices preserve R = 0.494. The nearest balance occurs at q = 1, with X = −0.004. The next legal carry gives X = +0.006. Exact balance requires the inadmissible q = 7/5.
- Reciprocal scaling (λa,b/λ) preserves H. Moving to the next adjacent pair (b,c) generally changes H by √(c/a), with first squared factor 71/200. The log-coordinate change ½ log(b²/ac) took 43 positive and 18 negative signs on the 61 certified positive triples through index 64.
- Raw depth means and variances add under convolution, checked to 10⁻¹³ on the 64-place profile. Carrying through the entire product can change both. For 1.2 × 1.5 the raw mean is 1/2 and the carried mean 4/9. Every fixed linear depth-only projection invariant to all radix-β carries must satisfy βvₖ = vₖ₋₁. Such a projection supplies only one direction.

**Observer choice.** Start the scalar iterations at a/H and b/H. Their product is 1 and the first log is exactly the pair coordinate ½ log(a/b). This combines two existing operations in a new comparison. The signed trace is a map iterate, with no claim that the multiplication layers evolve. Both paths are computed independently.

### A correction to the positive diagonal map

[Reciprocal Rational Maps](C:/Users/Notandi/Desktop/Research/3/Reciprocal_Rational_Maps__Self_Dual_Hinges__and_Toroidal_Phase_Lifts.pdf), §§4–8 and Appendix B, uses the plus convention also available in [Rhythm](../TriOcta_Lab/RHYTHM.md) and [Flow lab](../TriOcta_Lab/FLOW_LAB.md). This view extends the positive diagonal to λ below 1, outside the earlier shortcut. For λ = A = B > 0 and x > 0 set

    f(x) = (λx⁴ + λx² + 1)/(x⁴ + λx² + λ),   s = x + 1/x ≥ 2.

The denominator is positive. Retain x = 1 separately. After removing x−1 and dividing by x² in the cross-multiplied polynomials, the remaining factors are

    f(x) = x       ⟺   s² + (1−λ)s − 1 = 0     (x ≠ 1)
    f(x) = 1/x     ⟺   (s+1)(λs−1) = 0         (x ≠ 1).

Thus 0 < λ < 1/2 gives a distinct reciprocal two-cycle. For 1/2 ≤ λ ≤ 5/2 only the hinge remains. For λ > 5/2 there is a fixed pair. At either boundary the additional pair has coalesced at x = 1. Theorem 2's printed root t = −2 + 1/λ² is correct. Its purported exclusion for every λ > 0 fails below 1/2. **Choose 2 ↔ ½ at λ = 0.4** to see the exact counterexample. The tests insert both positive representatives into the original rational function at 1,391 diagonal settings. The derivative f′(1) = 4(λ−1)/(2λ+1) also distinguishes a persistent hinge from an attracting one. At λ = 9 it is 32/19 > 1.

[Chirality and throat uniqueness](C:/Users/Notandi/Desktop/Research/3/Chirality_Uniqueness_Alpha_Projector.pdf), §§2–5, needs three qualifications.

1. A continuous positive path avoiding 1 stays on its side. A discrete map can trade sides in one update. Also x and 1/x have the same folded t = s²−2. The signed complex oscillator phase would require an independent identification with the chosen side. The [Portal](../TriOcta_Lab/PORTAL.md) experiment should keep measuring its own chirality.
2. For any chosen r₀ > 0, x = r/r₀ puts the hinge at r₀. Setting r₀ = φ is a calibration. The rounded mouth values give xₐxᵦ ≈ 0.99997635. Their near-reciprocity is consistent with that choice. The fixed point alone cannot select the absolute throat scale.
3. At λ = 12, t = (119 + 55√5)/2 = 32 + 55φ ≈ 120.99186938. The paper's 2⁵ and 2⁴ denote powers. Adding 16 gives 136.99186938, smaller by 0.04412970 than the number quoted in §5.4. This is an arithmetic comparison without a physical calibration. The observer does not add this shift to the shell coordinate.

The static toroidal lift is also distinct from time evolution. Integrating cos(12x) over [0,π] gives zero. Discrete sampling at x = nπ/6 instead gives one each time. [Rhythm](../TriOcta_Lab/RHYTHM.md) already covers sampling and phase averaging.

## 4 · A signed return and an earlier return of the stock

[Memory in Motion](C:/Users/Notandi/Desktop/Research/4/Memory_in_Motion_v0.1.pdf), §§2–7, separates a stationary native triad with an explicit observer, prescribed carrier pulses with passive delayed observations, a separate transport extension and continuous reciprocal chiral exchange (RX). An exponential observer with innovations ±j has a block-order contrast 2j(1−aⁿ)²aʰ. That distinction comes from the added observer. In the pulse comparison a delayed sample can refer to an earlier nonzero field even when the current field vanishes. In RX the source is endogenous. Only the last model supplies this instrument. The [Recursive Time](../TriOcta_Lab/RECURSIVE_TIME.md) scalar drives are distinct equations, with no established exact reduction from RX.

**Try One circuit, Signed return, then Zero crossing.** In [the prepared symmetric family](C:/Users/Notandi/Desktop/Research/4/Memory_in_Motion_v0.1_Research/trioctagon-memory-in-motion/publication/main.tex) all coefficients are one. The finite triangular contacts have half-support L/32. Odd frequencies jπ/L avoid every spatial resonance. The first cosine coefficient is fixed at a and the invariant D is determined along with higher coefficients. Thus Z(t+T) = −Z(t) and Hᵣ(t+T) = Hᵣ(t) for Hᵣ = Z²/2. A nonzero first harmonic fixes the signed minimum period. The second harmonic of Z² stays nonzero by the paper's coefficient bound, establishing T as its minimum period.

I recomputed the finite-contact integrals by composite Simpson quadrature, projected the nonlinearity on 256 equally spaced phases and iterated the reduced harmonic equations. An independent test integrates the two cubic pieces by moments. Their m-th moment over [0,2] is (2ᵐ⁺⁴−4)/[(m+1)(m+2)(m+3)(m+4)]. The resulting sine series checks the Green coefficients without taking derivatives of noisy data.

| Check at a = 0.4 | Result |
|---|---|
| D with eight odd modes | 2.272816524833368 |
| Z(0) | 0.400664602363625 |
| Signed period 2T | 6.74125587005557 model units |
| Relative RMS lag distance at T | 2 for Z and approximately 0 for Z²/2 |
| Y = dZ/dt at T/2 and 3T/2 | −0.37094847 and +0.37094847 |
| Maximum harmonic residual with 1, 2, 4, 8 modes | 4.79 × 10⁻⁴, 2.04 × 10⁻⁶, 1.86 × 10⁻¹², 1.11 × 10⁻¹⁶ |

Each residual tests the retained modes plus the next four odd modes. It is a finite consistency check, with neither a continuum error bound nor a proof of stability. The signed return is built into the odd ansatz. The calculation solves for its shape and selected invariant. The proof in §4 supplies existence for 0 < a ≤ 0.4 in the stated ball. The instrument samples 0.01 through 0.4.

**What fails when the carrier starts empty.** The [independent review](C:/Users/Notandi/Desktop/Research/4/Memory_in_Motion_v0.1_Research/trioctagon-memory-in-motion/INDEPENDENT_REVIEW.md) and [investigation 06](C:/Users/Notandi/Desktop/Research/4/Memory_in_Motion_v0.1_Research/trioctagon-memory-in-motion/research/NEW_RESULTS.md) identify the invariant C = exp(−AZ)Ω on this leaf. Empty stores and the prepared C force the stationary real state. Unloading the original preparation also removed 14.95% of total trial stock. A launch matched for H, D and J changes C. The finite-width contact argument rules out active empty-to-empty carrier returns strictly before T in the continuum. At T the exclusion also covers the offset symmetric sector. Later times remain open.

I inspected all 23 archived numerical array files in the [evidence folder](C:/Users/Notandi/Desktop/Research/4/Memory_in_Motion_v0.1_Research/trioctagon-memory-in-motion/evidence) and recomputed full-state return distances from the N = 64 samples over T < t ≤ 60T. The sampled minima were 0.068936 unloaded, 0.110459 matched offset, 0.031556 at phase 0.2 and 0.217528 at phase π/2. The dark N = 32 control stayed stationary. The paper additionally refines minima between samples. The tight recomputed finite orbit at N = 64, a = 0.4 has an endpoint discrepancy of 3.12 × 10⁻¹⁵ and the largest stored multiplier modulus exceeds one by 2.58 × 10⁻¹⁴. The earlier projected continuum orbit at that cutoff has endpoint discrepancy 3.59 × 10⁻⁷. Preserve that failed control. An inaccurate base orbit can distort the multiplier test.

## Reproduction

In Command Prompt activate the torment environment, change to [TriOcta_Lab](../TriOcta_Lab), then run `node tests\atlas_desktop.mjs`. This checks all presets, the integer six-ring reconstruction, the SRG prefix, 1,391 diagonal settings and 40 amplitudes. The archive counts and stored array comparisons above were separate read-only inspections. The companion's 34 formal statements cover selected algebra and bounds. Its full continuum arguments remain analytical.
