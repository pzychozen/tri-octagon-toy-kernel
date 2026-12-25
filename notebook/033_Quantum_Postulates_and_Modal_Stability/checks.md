# 033 · Derivations, controls and suggested edits

[Overview](README.md) · [First paper](quantum_postulates-1.pdf) · [Modal companion](<Modal Structure and Stability in an SRG-Inspired-1.pdf>)

## 1. Common and transverse sectors

[Atlas entry 01, items 2 and 4](../../../wt-swct-pub01/research/mathematical_atlas/entry_01_complex_triad/TRIOCTAGON_ATLAS_01_CLOSEOUT_v0.1.md) and the [lab core](../TriOcta_Lab/kernel_torment/core.py) use e = (1,1,1)ᵀ, P = eeᵀ/3, Q = I − P and L₃ = −3Q. The isolated graph step is P + (1 − 3g)Q. At g = ⅔ it is the self-adjoint involution R = P − Q. Retain the onsite and phase terms when discussing an actual lab record. The control below uses only the isolated graph step.

For finite nonzero Ω form a normalized copy u = Ω/‖Ω‖ and the rank-one matrix D = u u†. This is a mathematical observation of the triad. It discards the scale and common phase. A direct expansion gives

    (D + R D R†)/2 = P D P + Q D Q = B(D).
    D − B(D) = P D Q + Q D P.
    Bη(D) = B(D) + η[D − B(D)]
           = (1 + η) D/2 + (1 − η) R D R†/2,     0 ≤ η ≤ 1.

For any linear power measurement Tr(FD), B(D) gives the arithmetic mean of the two powers. Averaging the complex amplitudes first would give (u + Ru)/2 = Pu, which loses the entire transverse component. This distinction is essential.

A direct specialization of [§2.12, p. 12](quantum_postulates-1.pdf#page=12) gives a continuous family. Use one real diagonal jump operator in the sector basis, L = √(ν/2) R, ν ≥ 0, and no Hamiltonian. Then

    dD/ds = (ν/2)(R D R† − D),       η = exp(−νs).

The equal eigenvalues in the two-dimensional Q sector protect its internal cross terms. Only P↔Q terms decay. The ideal average B is the η = 0 limit of that family and also an exact finite two-point average for the graph reflection. No physical value of ν or s has been assigned.

Write c = ‖Pu‖². Orthogonality gives

    u†Ru = 2c − 1,
    Tr B(D)² = c² + (1 − c)²,
    ‖D − B(D)‖²_F = 2c(1 − c) = [1 − |u†Ru|²]/2.

These are global matrix statements. A particular detector can miss the removed component entirely.

## 2. Obtaining a pair mean from one sample

Use the [lab’s dual-face formula](../TriOcta_Lab/OBSERVATIONS.md) at y = 0 and 550 nm. At x = 1 the phases are 0 and ±2π/3. Their phasors sum to zero. Both normalized detector vectors therefore lie in Q, so Bη preserves both powers for all η. At x = 1.5 both faces use the same normalized vector (1,−1,−1)ᵀ/√3.

Let u = we + ζ, with w the mean and Σζᵢ = 0. Set a = |w|², b = |ζ₁|², h = Re(conj(w) ζ₁). Then

    c = 3a,       p₁ = a + b + 2h,
    I = |−w + 2ζ₁|²/3 = (a + 4b − 4h)/3.
    I(Ru) = (a + 4b + 4h)/3.
    I(B(D)) = (a + 4b)/3 = (4p₁ + 6I − c)/9.
    I(Bη(D)) = I(B(D)) + η [I − I(B(D))].

The expression I(B(D)) denotes the detector’s linear measurement on the matrix. Full dephasing in the three original channels replaces D by its diagonal. It would yield ∑pᵢ/3 = ⅓ at either position. This provides a separate control. The x = 1 transverse identity is specific to the stated wavelength and geometry.

### Finite-record check

Read every consecutive pair from the three CSVs in [032](../032_Plasticity_and_Stability). Use 2,000 rows per seed. The historical settings for seeds 24 and 62 are (g, ε) = (0.6668, 0.0002). For seed 308 they are (0.6670, 0.0005). For each j = 0,…,1998, use the row j columns I1, center, A1.0 and A1.5. A1.5 denotes one face and equals the other here.

    target(j)     = [A1.5(j) + A1.5(j+1)]/2
    projected(j)  = [4 I1(j) + 6 A1.5(j) − center(j)]/9
    abs_error     = |target(j) − projected(j)|
    hold_error    = |target(j) − A1.5(j)|
    x1_error      = |A1.0(j+1) − A1.0(j)|/2
    channel_dephasing_error = |target(j) − 1/3|

[Error summaries](pair_errors.csv) report fractions. Multiply by 100 for percentage points. The short window uses the last 100 adjacent pairs, indexed by ending samples 1900 through 1999. [Selected data](selected_pairs.csv) include pairs beginning at 998–1012 and 1984–1998. Consecutive pairs share samples. The target contains the current observation. A next-sample prediction 2 projected(j) − A1.5(j) has exactly twice the absolute error. These figures concern these three saved records only.

| Seed | Pairs | Median absolute error, percentage points | Maximum, percentage points |
|---|---:|---:|---:|
| 24 | 1,999 | 0.018240 | 0.050978 |
| 62 | 1,999 | 0.002935 | 0.022085 |
| 308 | 1,999 | 0.011405 | 0.066360 |

I independently checked the one-frame identity on 100 normalized complex triples. For j = 0,…,99 the real part was (cos(0.749j), sin(0.147j), cos(1.43j)), the imaginary part (sin(0.991j), cos(0.123j), sin(0.543j)). Direct reflection and the scalar formula agreed to within 2 × 10⁻¹⁶. The algebra gives the exact result.

## 3. What the two January papers share

For the mixed flow, skew symmetry gives dC/dt = r‖∇C‖². On a J-invariant plane with Hessian λI, the linearized map after duration h is exp(λrh) times rotation by λh. Only λ ≠ 0 gives a finite turn period. For λ < 0, r > 0, the amplitude factor per turn is exp(−2πr). In this formula r is a ratio of the two time increments under a chosen scaling. The lab’s third-harmonic |S|, the center fraction c and the paper’s functional C are different quantities.

For the [scalar memory modes, equations 9–18](<Modal Structure and Stability in an SRG-Inspired-1.pdf#page=4>), the stacked linearization has blocks

    K = [[a, γ], [1 − ρ, ρ]],
    T = a + ρ,        d = aρ − γ(1 − ρ),
    Δ = T² − 4d = (a − ρ)² + 4γ(1 − ρ).

For real a and 0 ≤ ρ < 1, Δ < 0 needs negative feedback γ. In the complex regime, the eigenvalues have radius √d and principal angle ω = arccos(T/(2√d)). A decaying complex pair has envelope loss per principal radian −log(√d)/ω. This is a way to compare with the mixed flow after choosing modal coordinates and resolving angular aliasing. The raw (x,m) plane may distort circles. There is no derived equality between that loss rate and the gain-to-leak ratio κ = γ/(1 − ρ).

**Golden memory control.** κ = φ implies γ = φ(1 − ρ) > 0. The two real roots straddle ρ because the characteristic polynomial at ρ is −γ(1 − ρ) < 0. Both roots lie strictly in (−1,1) exactly when the polynomial is positive at both endpoints. Thus

    −1 + φ(1 − ρ)²/(1 + ρ) < a < 1 − φ(1 − ρ).

This open interval exists exactly when ρ > (φ − 1)/(φ + 1) = φ⁻³ ≈ 0.236068. A mode with a = 1 cannot satisfy the test. This concerns the linearization at the origin. Nonlinear saturation can change the subsequent behavior.

Taking a = −ρ cancels the trace, giving K² = [ρ² + γ(1 − ρ)]I directly. For ρ = ½ and κ = φ, K² = (1 + φ)I/4 = (φ/2)² I. This is a scaled involution. In general it is not an orthogonal reflection under the original Euclidean metric. The return after two steps does not require golden closure. Other positive gains also give a scalar square here. The closure fixes its scale.

## 4. Suggested editorial corrections

### Coherence–Selection Dynamics

- **Pages 5–7, §§2.6, 2.9 and 2.10.3.** With C = −E and δC/δψ* = −Hψ, the Schrödinger sign requires +i/ℏ multiplying that derivative. The printed product of two minus signs gives +iHψ/ℏ. Use the paper’s complex derivative convention consistently. Separate the dimensionless complex structure with J² = −I from its rate scaling.
- **Pages 7 and 16–17.** Skew-adjointness conserves C under the real metric. Norm preservation also needs ⟨∇C, Jψ⟩ = 0. Lemma 2.3 already gives this through phase invariance. In the real plane take C(x,y) = x and J(x,y) = (−y,x). Then (x,y) evolves as (x₀,y₀+t). C stays fixed while the norm generally changes. A self-adjoint H gives the familiar linear unitary case. Skew-adjointness alone does not specify a unique operator. The zero orbit is a point. Corollary 2.4 can refer directly to Lemma 2.3.
- **Pages 4–6 and 10–12.** Normalization makes a chosen squared-amplitude probability rule sum to one. It does not derive that rule. For imaginary-time filtering, specify normalization and initial ground-state overlap. A decreasing relative entropy of coherence can leave a set defined by a lower bound on that quantity. Use an upper bound for a low-coherence target. Pure dephasing retains populations, so diagonalization alone leaves the selection of a single outcome unresolved.
- **Page 12, Lemma 2.1.** In the dissipator-only calculation, complex diagonal jump entries retain i Σ Im(λₖᵢ conj(λₖⱼ)) in the coefficient alongside −Γᵢⱼ. The stated exponential holds for magnitudes. To obtain the printed elementwise formula, take real diagonal jumps and remove Hamiltonian mixing and relative phases. The example above satisfies those restrictions.
- **Pages 13–15.** The displayed leading Moyal correction has the stated −ℏ²/24 coefficient by the sine expansion. Keep the series formal or asymptotic until the norm, regularity and uniform remainder control for the chosen symbols are given. The first omitted differential term alone does not bound the entire remainder.
- **Pages 18–20.** Lemma 2.7’s chain rule holds given the two-time surface. A smooth surface solving both autonomous equations needs compatible mixed partials. For constant J, this requires (HJ − JH)∇C = 0 along it, where H is the Hessian. The mixed one-time ODE can be defined directly without that assumption. Lemma 2.9 gives the exact solution of the linearization on the stated scalar-Hessian plane. With only twice continuous differentiability the gradient remainder is o(‖δ‖). A locally Lipschitz Hessian suffices for the printed quadratic remainder.

### Modal Structure and Stability

- **Pages 2–5.** When memory feeds back, the autonomous state is (X,M). Require real spatial eigenvalues for the discriminant sign test. A negative real multiplier can alternate. Complex angles have an exact discrete angular repeat only if ω/(2π) is rational. A returning direction can have a changing amplitude.
- **Page 6, Proposition 2.5.** The proof divides by q − ρ while the premise permits equality. At a = ρ = q and γ = 0 the lower-left entry of Kⁿ is n(1 − q)qⁿ⁻¹. The spectral-radius conclusion and exponential stability survive, but a uniform Cqⁿ bound fails there. Use ρ < q in the proof or a slightly larger decay base q′ between q and 1 at equality.
- **Pages 7–9.** The rotation and envelope analogy requires an oscillatory mode and suitable coordinates. The two closure ratios use different variables. The last page’s Lemmas 2.5, 2.7 and 2.9 refer to the first paper. Prefix those references with the paper title to avoid confusion with the companion’s Proposition 2.5, Proposition 2.7 and Remark 2.9.

## Scope and source integrity

The [accepted router](../../../research_reference/TRIOCTAGON_RESEARCH_MANUAL_01_R2/accepted/candidate_atlas/QUESTION_TO_SOURCE_ROUTER.md) separates native updates, historical SRG programs and reduced observations. The [register](../../../research_reference/TRIOCTAGON_RESEARCH_MANUAL_01_R2/accepted/candidate_atlas/OPEN_QUESTIONS_AND_RESOLVED_GAPS.md) keeps physical time and global stability open. This scalar memory toy has its own dictionary. The [six-state replay](../TriOcta_Lab/SRG_REPLAY.md) retains its own modes and memory observation.

Original copies are retained with these SHA-256 values.

- First paper · 4977B3C5B04647851982A62A2D43F7632110CEDDFF37DA930D0F4935DF552FC0
- Companion · 6A3345D251878D1ABDBB97E5EA5FB6DE2E952B489AB449A5BCA03B1D2D794461
