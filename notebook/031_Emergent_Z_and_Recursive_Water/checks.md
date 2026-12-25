# 031 · Identities and controls

[Review and sources](README.md) · [Neutral samples](neutral_seed24.csv) · [Direction checks](direction_checks.csv) · [SRG transfers](srg_comparison.csv)

## 1 · Neutrality gives a lower bound on triangular order

Take the three unit complex numbers zₖ = exp(iθₖ). Define M = Σzₖ, D = z₁z₂z₃ and S = Σzₖ³/3. The water scripts set P = 0 exactly when |M| < 0.3. For larger magnitudes they test the sign of Re M, assigning equality to −1. The [lab coherence helper](../TriOcta_Lab/v40/phase_triad_sync.py) uses S. This comparison uses exactly three angles and no amplitude weighting.

Since z₁z₂ + z₂z₃ + z₃z₁ = D conjugate(M), expansion of the cube gives

    3S = M³ − 3M D conjugate(M) + 3D
     S = D(1 − |M|²) + M³/3.

Write m = |M|. For m < 0.3, the triangle inequalities give both curves on the plot.

    1 − m² − m³/3 ≤ |S| ≤ 1 − m² + m³/3
    P = 0  ⇒  |S| > 1 − 0.3² − 0.3³/3 = 0.901.

The lower limit is sharp. Take (−1, exp(iα), exp(−iα)) with cos α = (1 + m)/2 and let m approach 0.3 from below. The converse fails. Identical phases have |S| = 1 and |M| = 3. The script cutoff is essential. For instance, the alternative sine test on [water p. 61](recursive_water.pdf#page=61) uses a different definition.

## 2 · The face test has a bound of its own

At the [lab marker](../TriOcta_Lab/observations.py), x = 1, y = 0 at 550 nm, the three complex amplitudes are the three Fourier coefficients of z, each divided by 3. Call their magnitudes r, a, b in center, A, B order. Then r = m/3 and r² + a² + b² = 1. For unit inputs the cyclic autocorrelation of the coefficients at shift one is zero, because it is a nonconstant Fourier coefficient of the constant sequence |zₖ|² = 1. Its three summands have lengths ra, ab and br. Hence

    ab ≤ r(a+b)
    (ab)² ≤ r²(1 − r² + 2ab)
    ab ≤ r² + r.

Neutrality implies r < 0.1. The brighter of the two faces therefore satisfies

    max(a²,b²) = [1 − r² + √((1 − r²)² − 4a²b²)] / 2
               > [0.99 + √(0.99² − 4 × 0.11²)] / 2
               = 0.9776230413…

This bound applies to the three sampled modes under the stated optical convention. A broadband Y, an intensity integrated over the image, an arbitrary detector location or the native amplitudes of a general Ω require separate checks. Permuting the channel labels changes which face wins. A common phase leaves all three powers unchanged.

## 3 · What a threefold sheet retains

[Emergent Z, Eqs. 18–22](Emergent_Z.pdf#page=8) gives a global phase Φ and envelope H(ρ) = λ_VP R(1−ρ)^γ. On an interior ring 0 < ρ < 1 take the signed ratio h = Z_SRG/H. In the angle α = θ + Φ − θ_lock, the sector reduction drops out of sin(3α). Thus

    h(α) = sin(3α)
    h(α + π/3) = −h(α)
    2h(α)² = 1 − cos(6α).

The scripts' d6 and [Appendix A.10](recursive_water.pdf#page=55) give d6 = 2 mean(h(θₖ)²) if the water angles are the effective sheet angles. This is a mean of squares. Squaring a mean loses the variance term. The summed angular distances on water pp. 16–17 are a different statistic. The normalization in Eq. 22 takes an absolute value, which already hides the 60° sign reversal. H vanishes at the rim. At the origin the formula retains an angular dependence and gives no unique central height. An annular view avoids both ambiguities.

### A proposed comparison with the later phase operator

Give each channel its own copy of the signed sheet with common angular registration and equal weight. This is an additional choice. The November paper supplies one oscillator. On a common ring let α include the lock offset and let φₖ be each channel phase.

    hₖ(α) = sin(3(α + φₖ))
    gₖ(α) = cos(3(α + φₖ))
    meanₖ hₖ(α) = Im[exp(3iα) S].

So the **amplitude** of this mean sheet is |S| and its phase is arg S. If a single orientation is desired it is arg S divided by three modulo 120°, undefined at S = 0. Using the full arg S as the orientation inside a second factor of three would change the observable.

Let angle brackets denote uniform averaging around the ring. Product identities give

    2〈hⱼ hₖ〉 = cos(3(φⱼ − φₖ))
    2〈hⱼ gₖ〉 = sin(3(φⱼ − φₖ))
    2λ〈gₖ Σⱼ hⱼ〉 = λ Σⱼ sin(3(φⱼ − φₖ)).

The last line is the phase increment in the [TORMENT helper](../TriOcta_Lab/kernel_torment/core.py). Equivalently one third of the derivative of the pair overlap with respect to φₖ gives the sine term for j ≠ k. This representation concerns only the phase step. In a full update the angles must be taken after the nonlinear and graph prestage. The stored scalar z uses a clock angle, a cosine and time decay. The sheet here leaves that law and all stored Z vectors untouched.

Uniform samples at αₗ = 2πl/N − 0.244 integrate these products exactly when N does not divide 6, because the remaining sixth harmonic sums to zero. Eight works. At six samples hₖ alternates between one number and its negative. One component of the angular signal is missing. A second six-point ring offset by 30° recovers it. This gives a specific way to test a loss of information in the [cycle](Recursive_Cycle.pdf#page=2). Many sample counts work, so this argument alone cannot select an octagon or establish the proposed physical cycle.

### Numerical control

The [saved seed 24 run](../TriOcta_Lab/runs/20261224-075609-de3726/config.json) has g = 0.6625, ε = 0.003 and phase coupling zero. I used the lab's read_history on all 5,000 rows. All three channels were nonzero in every row. The smallest phase-only |M| was 1.258896. I used these normalized complex samples as **test inputs** for the isolated phase helper at λ = 0.02. This does not replay the trajectory under different coupling.

I reconstructed S using 2i〈exp(−3iα) meanₖ hₖ〉. For the kick I multiplied each input by exp(i 2λ〈gₖ Σⱼ hⱼ〉) and compared with the actual helper. [Maximum absolute differences](direction_checks.csv) were 9.51 × 10⁻¹⁶ or less for S and 2.78 × 10⁻¹⁶ or less per output component with eight directions. The six-direction control gave errors of 1.0 and about 0.0475 respectively. Twelve and twenty-four recovered both to floating-point precision.

The accepted [handoff](../../../research_reference/TRIOCTAGON_RESEARCH_MANUAL_01_R2/accepted/candidate_atlas/AI_HANDOFF_CONTEXT.md), [kernel history](../../../wt-swct-pub01/papers/KERNEL_HISTORY_AND_COMPARISON/source/KERNEL_HISTORY_AND_COMPARISON_v0.1.md) and [harmonic-three ledger](../../../wt-swct-pub01/research/mathematical_atlas/entry_01_complex_triad/TRIOCTAGON_HARMONIC3_PROVENANCE_LEDGER_v0.1.md) distinguish the November single oscillator from the December v3.9 pairwise operator. An exact way to represent an equation today cannot date its invention.

## 4 · Two tests before treating a direction as stable

- [Emergent Z, pp. 6–7](Emergent_Z.pdf#page=7) identifies orientations modulo 120°. V₀[1−cos(3(φ−φ₀))] has one minimum per such interval. The point 60° from that minimum is a maximum. The signed sheet supports a reversal, but two stable orientations would require further dynamics or a different potential.
- For the isolated [water update, pp. 47–48](recursive_water.pdf#page=47), θ′ = θ + 0.12 sin(6θ), the multiplier at θ = nπ/3 is 1.72. The multiplier at the intervening 30° offsets is 0.28, though a triplet entirely there has d6 = 2 and cannot activate the hexagonal branch. With a minus sign the target multiplier would be 0.28. This is a proposed control. Noise, drift, neighboring domains and switching remain in the scripts. Similarly the positive bias term with reference zero favors π locally, consistent with the blue outcome of the first plot.

## 5 · How the replays were counted

Command Prompt, conda environment torment, NumPy 2.4.4, Matplotlib Agg. Each unchanged script ran with np.random.seed(24) reset immediately before runpy.run_path. I used the supplied dimensions, noise and drift, measured the recorded post-update angles and checked P_hist against them. I computed both deviations on the same rows for the tables. The simulation chooses its branch from the preceding state. Its middle branch retains drift, bias, neighbor coupling and noise with neither local sine term. The octagonal test gates first-harmonic alignment. The variants implement no explicit eightfold restoring force.

In [the totals](water_seed24.csv), a reversal is a sign change between consecutive nonzero observations at one site. A gap of one or more zeros counts once as a reversal via zero if the departing sign differs from the arriving one. A direct transition can still have unresolved motion between samples. The zero, hexagonal and octagonal statistics use their own tests.

In [the neutral rows](neutral_seed24.csv), update counts start at 1 and domain indices at 0. Each row includes angles in radians, |M|, |S|, normalized center power, both face powers, both broadband luminances and both cosine deviations. The lab function fields received exp(iθ)/√3 at offset 1. For [the SRG comparison](srg_comparison.csv) I used the [existing trace](../TriOcta_Lab/srg_replay.py) from a balanced positive launch with flip disabled, selecting complete transfers. Counts describe the sampled histories. Only the algebraic bounds apply independently of seed.
