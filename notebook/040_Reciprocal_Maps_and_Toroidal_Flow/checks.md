# 040 · Equations and source checks

[Review](README.md) · [Paper](originals/toroidal_ns_paper-1.pdf) · [Companion](originals/companion_note-1.pdf) · [JSX](originals/rtm_exploration%281%29.jsx) · [Arithmetic outputs](explorer_checks.json)

## What the averaging does

Use the unwrapped phase Φ from equations (8)–(9) on page 4. Set p = 12/π, A > 0, γ > 0, κ₀ > 0 and |η| < 1. Differentiating Y = κ^(2−p) with respect to Φ gives

$$
\frac{dY}{d\Phi}=-\frac{(p-2)A}{\gamma}(1+\eta\cos 12\Phi).
$$

Thus with s = Φ − Φ₀,

$$
Y(s)=\kappa_0^{2-p}-\frac{(p-2)A}{\gamma}
\left(s+\frac{\eta}{12}[\sin(12(\Phi_0+s))-\sin(12\Phi_0)]\right).
$$

Over any completed π/6 advance the sine difference vanishes. The same is true for a complete π circuit. This gives an exact decrement in Y for every completed cycle, regardless of initial phase. At fixed starting amplitude and speed it bounds the shift in terminal unwrapped travel from the unmodulated value by |η|/6 radians. **The phase itself has a finite distance left to travel** because p > 2. Y decreases to zero at the unique positive root s*. There is no requirement that a circuit finish.

The time to divergence is the finite integral

$$
T_* = \gamma^{-1}\int_0^{s_*}Y(s)^{1/(p-2)}\,ds.
$$

For γ = 0 the phase is fixed, and the exact time is κ₀^(1−p) divided by A(p−1)(1+η cos 12Φ₀). For all phase histories with the same amplitude equation, writing T₀ = κ₀^(1−p)/[A(p−1)] gives T₀/(1+|η|) ≤ T* ≤ T₀/(1−|η|). The positive background term survives even when the cosine integrates to zero. The broader inference in the informal theorem on p. 7 fails already at the scalar level.

**A useful bound on speed.** Integrating the derivative of κ^(1−p) gives

$$
T_*-T_0=-\eta\int_0^{T_*}\cos(12\Phi(t))\,dt.
$$

Write the cosine as the time derivative of sin(12Φ) divided by 12γκ. Integrate by parts. Since κ increases to infinity, the endpoint term at T* vanishes and the integral of κ̇/κ² equals 1/κ₀. Consequently

$$
|T_*-T_0|\leq\frac{|\eta|(1+|\sin12\Phi_0|)}{12\gamma\kappa_0}.
$$

Fast transport suppresses sensitivity of the divergence time to the periodic modulation. The limit is the finite unmodulated time. The bound controls the size of the shift, with no implied monotonicity for individual starts.

For κ₀ = 1, Φ₀ = 0, A = 0.01 and γ = 1, the three respective times for η = 0, 0.5 and 0.95 are 35.464531, 35.465300 and 35.465774. In the last case 17.4960 circuits elapse before divergence. The submitted JSX's explicit Euler traces stop around 35.47 after an update crosses a numerical limit. [Reference times](collapse_times.csv)

[phase_check.py](phase_check.py) solves for s* by bracketing and integrates using Gauss–Legendre quadrature in intervals of at most π/6. A fourth-power change of variable concentrates nodes near the endpoint. Across 540 starts, switching from 32 to 48 nodes per interval changed computed times by at most 2.53 × 10⁻⁹. This is a numerical cross-check. The nearest computed time to the cutoff is over 0.48 away. Both quadrature counts agree with the submitted scan at all 18 speeds. The scan also changes starting amplitude with starting phase, so comparisons across starting states do not isolate the effect of phase.

### The two sampling choices

The explorer's D24 drawing, lines 523–552, has a 24-segment polygon with twelve markers 30° apart. Its torus path at lines 583–595 uses x = πt and u = 2πt. The companion pp. 1–2 specifies twelve positions separated by 15° in the π coordinate. These conventions agree if one converts x to u before plotting. The polar chart at lines 1005–1015 separately uses r = |cos 6θ| on a full circle, so r² = (1 + cos 12θ)/2. It samples the peaks at θ = kπ/6.

The [lab clock](../TriOcta_Lab/kernel_torment/core.py) uses θ = 2π × index / steps with [12 steps by default](../TriOcta_Lab/catalog.py). Its z envelope uses the third harmonic with an offset. Neither the new projection test nor the March equation defines the native step. For a half-turn about the balanced axis, the projected bearing shifts by π whenever the projection is nonzero. In [projection_check.py](projection_check.py) a projection shorter than 10⁻¹⁰ of the full norm is excluded. The smallest observed relative lengths were 0.0001173 and 0.0002132. Both are above the cutoff.

## Which lock is being measured?

The supplied real map is

$$
f(x)=\frac{Ax^4+Bx^2+1}{x^4+Bx^2+A}.
$$

This is the plus-sign paper convention of [034](../034_Three_Way_Dual_Scan/checks.md). Its reciprocal identity follows by reversing the polynomials, wherever defined. Three tests in the material are distinct.

* The JSX finder, lines 32–48, tests approximate **output levels** ±1 on a grid. For A = π and B = e the exact real +1 inputs are ±1. Neither is a pole. The grid misses both at its default tolerance and returns an empty array. There is no real −1 input here.
* The companion p. 2 mentions f(x) = 1/x. At these parameters the map is positive and increasing on the positive axis. The only such real solution is 1.
* The orbit question requires f(x) = x. For x > 0 write y = x + 1/x. With D the denominator and N the numerator,
  
$$
xD-N=(x-1)x^2\left[y^2+(1-A)y+B-A-1\right].
$$

At π,e there is exactly one quadratic root larger than 2. The other is negative. Solving x + 1/x = y for the admissible root gives **0.449576523712** and **2.224315432984**. Both derivatives equal 0.622689426746. At x = 1 the slope 4(A−1)/(A+B+1) equals 1.248764920812. The quotient is positive and has derivative

$$
f'(x)=\frac{2x(A-1)[B(x^4+1)+2(A+1)x^2]}{D^2}.
$$

On x > 0 the derivative is positive at these settings. The sign of f−x from the factorization points toward the lower attractor on (0,1) and the upper attractor on (1,∞). Monotonicity prevents overshoot, so each orbit converges to its corresponding fixed point. Negative inputs first lose sign by even symmetry, and x = 0 maps to 1/A. An exact starting value of 1 stays at 1. The result applies to this scalar map and these parameters only. The attraction statement adds a dynamical question to the static [Flow lab](../TriOcta_Lab/FLOW_LAB.md#reciprocal-locks) comparison.

## What overlaps the lab?

| Supplied JSX and draft | Check against the local implementation |
| --- | --- |
| Scene, lines 354–522 | The balanced axis reappears. The two staggered rings per panel use chosen radial and height offsets. Preserve the lab's welded shell. The E8 switch rescales the cuboctahedral vertices by 1.16. No E8 root projection is computed in that block. The three thresholds at 642–650 are rounded constants from the [004 comparisons](../004_Reciprocal_Asymmetry/REVIEW.md). |
| Six-state SRG, 1036–1122 | The common projector and corridor phases overlap [November SRG](../TriOcta_Lab/srg_replay.py). The JSX applies a real helicity rotation and multiplies the entire state by one positive scalar before normalization. Its REFU slider therefore cancels algebraically. Changing 0 to 0.8 across 300 steps changed the five reported quantities by at most 1.89 × 10⁻¹⁵. The lab evolves the raw state and separately scales common and transverse components. |
| RSB, 1127–1187 | The JSX evolves nonnegative band energies through diffusion, a tilt toward the largest band and renormalization. Diffusion remains active at α = 0. The [lab engine](../TriOcta_Lab/v40/rsb_model.py) instead carries complex channel, phase and helicity amplitudes. The sampled surrogate entropies decrease, with zero rate of crossing the 0.8 collapse criterion in the seven checked settings. |
| Plasticity, 1192–1319 and 1569–1579 | The explorer mixes a rotated neighbor into each channel, normalizes and reads the change in the argument of the sum. This differs from the [native prestage and phase kick](../TriOcta_Lab/kernel_torment/core.py) and [SIMS velocity](../TriOcta_Lab/v40/definitions.py). The default 45-point scan skips 0.667. The largest mean peak was 0.001179 radians against a 0.05 threshold. Its reported mean last-hit index was zero throughout, which by itself does not distinguish an initial hit from no hits. |
| Exponent gap, 1433–1484 | The difference 12/π − 11/3 is exact arithmetic. The curve explicitly inserts the proposed gap as a cosine amplitude. It does not estimate an exponent from the trajectory. Equations (8)–(9) supply no derivation of 11/3. |
| Regularity, 1321–1343, 1546–1550, 2073–2123 | 30 trials per speed, labels scaled to 50. The displayed curve retains trial zero, although the axis suggests a mean. The source code checks one extra Euler update past the stated cutoff. The collapse routine advances phase using the incoming amplitude and the scan uses the updated amplitude. These details do not affect the independent continuous-time count. |

### Vorticity comparison

The standard periodic De Gregorio formulation uses **uₓ = Hω** with the additive velocity constant fixed, for example, by zero mean. See [Jia, Stewart and Šverák, Eq. (1.3)](https://arxiv.org/pdf/1710.02737#page=1). The draft, Eq. (7), and the JSX, line 971, use **u = Hω** in advection. The solver's particular Fourier signs also return −2 at x = 0 for the derivative of sin(2x), whose derivative there is +2. The arithmetic test returns +1 there for the Hilbert transform instead of −1 under the usual negative-i-sign convention. The JSX uses 64 grid samples, fixed harmonics and a final time of 0.4. Figure 2 describes 512 modes and random perturbations. The vorticity routines do not apply the scalar rosette modulation or the 12/π power.

A direct check of the topology argument is possible even for periodic CLM. With H sin(2nx) = −cos(2nx), take r = t/2 and

$$
\omega(x,t)=-\sum_{n\ge1}r^{n-1}\sin(2nx)
=\frac{-\sin(2x)}{1-2r\cos(2x)+r^2},\qquad 0\le t<2.
$$

Termwise multiplication with Hω cancels the difference frequencies in pairs. At frequency 2n the sum-frequency coefficient is −(n−1)r^(n−2)/2 for n ≥ 2, exactly the time derivative. Thus this is a smooth π-periodic solution of ωₜ = ω Hω until the supremum 1/(1−r²) diverges as t approaches 2. This checks the compactness claim of §4.2 for CLM. It makes no assertion about global regularity in the advective model or in 3D.

## Provenance and reproduction

The two PDFs match the [local March record](../../../trioctagon-physics/research_files/sources/Zenodo_research/18974544/) byte for byte. The JSX matches [DOWNLOAD_RTM](../../../trioctagon-physics/SRG_REDISCOVERY/CHARACTER_TOROID_SOURCE_RECOVERY_20261018/attempt_001/source_snapshots/DOWNLOAD_RTM.jsx), a separate snapshot from JSX_RTM_V2. See [earlier source recovery](../../../trioctagon-physics/SRG_REDISCOVERY/CHARACTER_TOROID_SOURCE_RECOVERY_20261018/attempt_001/SRG_CHARACTER_TOROID_SOURCE_LOCATORS.md). The earlier recovery and the current review use different questions.

[File identities](sources.csv) · [Checked JSX functions](explorer_check.mjs) · [Independent scalar times](phase_check.py) · [Projected harmonics](projection_check.py) · [Figures](figures.py)

Run in Command Prompt from this directory. The JSX check executes only the listed arithmetic excerpts of the hash-pinned source. It does not run React or the 3D scene. The replay imports the lab's existing recorder and writes tables here.

```bat
conda activate torment
node explorer_check.mjs
python -B phase_check.py
python -B projection_check.py
python -B figures.py
```
