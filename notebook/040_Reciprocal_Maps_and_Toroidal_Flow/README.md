# 040 · When does the clock hide a reversal?

[Notebook](../START_HERE.md) · [Main paper](originals/toroidal_ns_paper-1.pdf) · [Companion](originals/companion_note-1.pdf) · [Explorer](originals/rtm_exploration%281%29.jsx) · [Equations, source comparisons and checks](checks.md)

**24 December 2026 · Read-only review of the March material.** The three supplied files match earlier local copies byte for byte. The review separates three operations that are easy to confuse in an animation. Sampling an angle, averaging over time and iterating an update can give three different answers. All new calculations live here. No application or kernel changes were made.

## A clock that can hide half a turn

[Research 039](../039_Exchange_and_Half_Turn/README.md#the-half-turn) isolated a near reversal of the component transverse to the balanced axis. In that same projection let θ be the direction of a nonzero transverse vector. A half-turn adds π. Consider what happens to a phase marker that repeats m times per revolution.

$$
b_m(\theta)=e^{im\theta},\qquad b_m(\theta+\pi)=(-1)^m b_m(\theta).
$$

The third harmonic identifies a triangle up to turns of 120° and **distinguishes its reversed orientation**. The sixth and twelfth harmonics assign the same marker to both orientations. The third marker can generate the twelfth by raising it to the fourth power. Recovering the third from the twelfth alone requires a choice among four roots. This identity concerns a single projected direction. Taking powers and averaging across several channel phases generally do not commute.

![One projected direction read at three different harmonic orders](bearings.png)

I replayed the final 100 transitions for the 121 Research 039 runs ending below velocity 0.8. The settings were g = 0.6668, ε = 0.0002, λ = 0.001 and Δt = 0.02776. The observation uses the same two projection axes as [Half-turn](../TriOcta_Lab/web/seed-plots.js). For each real or imaginary triple (a,b,c), the plotted direction is the argument of

$$
z=\frac{a-b}{\sqrt2}+i\frac{a+b-2c}{\sqrt6}.
$$

The change score is half the distance between consecutive unit markers. Zero means identical and one means opposite. The figures below take the median within each run, then across runs. All 12,100 transitions were usable in each projection. Every per-run median of channel share change matched the archived [restart table](../TriOcta_Lab/data/axis_study.csv) to within 10⁻¹².

| Projected component | Direction, m = 1 | Triangle, m = 3 | m = 6 | m = 12 |
| --- | ---: | ---: | ---: | ---: |
| Real | 0.99999992 | **0.99999924** | 0.00235206 | **0.00470410** |
| Imaginary | 0.99999992 | **0.99999925** | 0.00235169 | **0.00470337** |

Even the smallest **per-run median** for the real third harmonic exceeded 0.99991. The largest real twelfth-harmonic median was 0.05095. This is a paired observation of the same state history. The phase in the March scalar equation, the projected bearing here, the mean of three tripled channel phases in Fingerprint and the kernel's discrete clock are different variables.

[All 121 runs](bearing_study.csv) · [Seed 24 by step](seed24_bearings.csv) · [Reproduction](projection_check.py)

### Where the angle convention matters

The main paper uses x on a circle of length π. The explorer draws its torus with a full azimuth u = 2x. The same modulation then reads cos(12x) = cos(6u). There are six cycles per circuit. Both m = 6 and m = 12 are blind to an exact half-turn of a full-circle bearing.

The lab's default observation clock has twelve ticks around **2π**. On those ticks alone, cos(12u) is always +1, while cos(6u) alternates ±1. On the companion's twelve positions x = kπ/12 around **π**, cos(12x) alternates ±1 as well. Equal averaging of the latter positions cancels the cosine. Neither table describes how long a trajectory dwells there. This distinction can explain apparently incompatible readings without changing the underlying run.

## A correction that leaves an exact result intact

The spatial cancellation in [Proposition 1, p. 2](originals/toroidal_ns_paper-1.pdf#page=2) is correct for nonzero harmonics. The conclusion about finite-time regularity on p. 7 does not follow. For the scalar growth equation with A > 0, κ₀ > 0, p = 12/π and |η| < 1,

$$
\dot\kappa=A\kappa^p(1+\eta\cos12\varphi)
\;\geq\; A(1-|\eta|)\kappa^p.
$$

The lower bound alone forces divergence in finite time. Even perfect cancellation of the modulation leaves the superlinear background term. For the paper's running phase, the exact quantity that loses the modulation over each completed circuit is **the change in κ raised to the power 2 − p, measured against unwrapped phase**. That change equals −(p−2)Aπ/γ per complete π circuit. Faster circulation can make the divergence time approach the unmodulated value. It cannot guarantee bounded amplitude. [Derivation and speed bound](checks.md#what-the-averaging-does)

![Survival at the chosen cutoff and the times of divergence of the same scalar solutions](times.png)

The supplied JSX uses 18 speeds and 30 starts per speed. Its own numerical cutoff leaves **539 of 540** alive at time 20. Integrating the continuous equations in phase gives the same count. The earliest divergence occurs at 19.51750, after just 0.14675 of a circuit. The last is at 40.65224. These are the explorer's starting conditions. The draft describes a different 50-start figure. No claim is made here about recovering that missing run or about three-dimensional Navier–Stokes.

[All 540 times](transport_scan.csv) · [Three example curves' endpoints](collapse_times.csv) · [Independent calculation](phase_check.py)

## What is worth keeping?

1. **Put the third and twelfth harmonics beside one another in Half-turn.** Add the sixth when using the torus azimuth. Keep the bearing, the discrete clock and the individual channel phases explicitly selectable. This would expose a motion that a rosette alone hides.
2. **Compare equal-angle and equal-time averages in Recursive time.** Show unwrapped travel, number of completed circuits, dwell times and the residual from the exact circuit law. Mark any incomplete final circuit. The scalar ODE can serve as a reference calculation with known answers.
3. **Extend Reciprocal locks with actual iteration.** The same printed function used in [034](../034_Three_Way_Dual_Scan/README.md) has two attracting positive fixed points at the explorer defaults, about 0.449577 and 2.224315. A third, at 1, repels. Repeated application retains which side of unity a positive starting value occupied while losing most information about its magnitude. The [fixed-point derivation](checks.md#which-lock-is-being-measured) separates these from ±1 output crossings.

I would keep the lab's existing SRG, RSB and SIMS implementations. The March substitutes change the state or update. The fluid comparison needs a corrected velocity law and numerical tests before being presented as a reference solver. [Detailed comparison](checks.md#what-overlaps-the-lab)

For the memory question, this gives a useful control. Score the same trajectories using a direction-sensitive marker and one invariant under reversal. If only the second stays steady, we have measured persistence of an equivalence class. A test of whether sharing a rhythm preserves **origin information** would still require the matched exchange controls of [039](../039_Exchange_and_Half_Turn/README.md).
