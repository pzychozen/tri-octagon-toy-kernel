# Two forward clocks and the eleventh step

[Download the offline clocks](https://github.com/pzychozen/tri-octagon-toy-kernel/raw/refs/heads/main/notebook/geometry/forward11/Forward11.html) | [Interactive source](Forward11.html) · [Supplied proofs](Forward11.lean) · [Clock arithmetic](Cadence.lean) · [Native detector](Detector.lean) · [Sign comparison](Signals.lean) · [Native preparation](Preparation.lean) · [Audit](checked.txt) · [Numerical checks](sample.txt)

**Hilmir's forward interpretation works.** The minus sign in a relative phase belongs to the measurement. It need not reverse a clock. There is also a way for the native harmonic-three update to distinguish two spin conventions that the sampled twelvefold modulation cannot separate.

## What eleven counts

Take a common zero, a positive first clock $A(t)=t/3$ turns and a second clock $B(t)=\sigma t/4$ turns. Read $A-B$ modulo one turn. The speed in twelfths per unit time is $4-3\sigma$. A negative mark means 330° measured in the positive direction.

| Spin of B | Times scanned | First +30° | First −30° | First relative return | Both clocks return to zero |
|---|---|---:|---:|---:|---:|
| Forward | Continuous or integer | 1 | 11 | 12 | 12 |
| Backward | Continuous | 1/7 | 11/7 | 12/7 | 12 |
| Backward | Integer | 7 | 5 | 12 | 12 |

With both forward, $11/3-11/4=11/12\equiv-1/12$. At an integer step $n$, each clock is one increment short of zero precisely when $3$ and $4$ both divide $n+1$. Their coprimality gives $n\equiv11\bmod12$. This is a statement about sampled positions. Continuous time has no last instant before closure.

The [cube's historical table](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/main/notebook/043_Monster_Cube/flags.csv) uses $4j+3\ell$ twelfths at channels $j$ and even Gray slots $2\ell$. To display the relative bearing take $j=n\bmod3$ and $\ell=-\sigma n\bmod4$. For forward spin the negative **table index** accounts for the subtraction. Both clock indices increase in the proposed model. Registration on this table does not require a walk along its directed graph.

## What the clocks conceal

At an integer tick the two relative angles differ by $n\pi$ radians. On even ticks the bearings agree. On odd ticks they are antipodal. Any axial observation modulo 180° therefore loses the distinction. Even the half-tick observations of $\cos(12\phi)$ agree, since the argument difference there is a multiple of $2\pi$. The continuous curves differ.

In contrast, at an odd tick the two values of $\sin(3\phi)$ are opposite, each of absolute value one. This suggests a stringent test. Does the distinction survive the third channel in [Paper G §2](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex)?

## A sign test independent of the third phase

Use phases of the **simultaneous prestage** $v$, before any synchronization kicks. Write $d=3(\arg v_A-\arg v_B)$ and $b=3(\arg v_C-\arg v_B)$. The [native kick](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/main/lean/TriOctagon/Native.lean) with strength $\lambda>0$ gives

$$
R=\frac{\delta_B-\delta_A}{\lambda}
=2\sin d+\sin b-\sin(b-d)
=2\sin d+2\sin(d/2)\cos(b-d/2).
$$

The third-channel term spans the entire interval with endpoints $\pm2|\sin(d/2)|$. Hence $\sin d\,R>0$ for **every** third phase exactly when

$$
4\sin^2 d-4\sin^2(d/2)=2(1-\cos d)(1+2\cos d)>0.
$$

Equivalently $-1/2<\cos d<1$. Measure the raw phase difference from the nearest multiple of 120°. The strict sign test works at every nonzero distance less than 40°. At 40° a third phase can cancel the difference exactly. At the odd clock samples the distance is 30°, so angular error less than 10° preserves the sign. At the exact marks the sharp lower bound is

$$
\sin d\,(\delta_B-\delta_A)\ge(2-\sqrt2)\lambda.
$$

Consequently the **two kick differences have strictly opposite signs** when the alternative clock pairs are supplied as prestage phases, even if the third channel differs arbitrarily between trials. In Lean, “discriminate” uses the actual native kick function, permits integer phase wraps and quantifies over every odd index. Sign means the sign of a real kick difference before phase wrapping. This does not assert opposite net rotation of full trajectories.

**Distance between trials.** The last bound measures each response from zero. Write $K_1$ and $K_7$ for the two real kick differences at a common odd step under the two supplied bearings. The signs oppose, so their distances from zero add.

$$
|K_1-K_7| \ge 2(2-\sqrt2)\lambda.
$$

The bound is sharp over the free third phases. In the formula for $R$, take $(d,b)=(\pi/2,5\pi/4)$ in one trial and its negative in the other. These choices produce $2-\sqrt2$ and its negative. Adding full turns to either argument preserves the response. [The two-trial inequality and edge values](Signals.lean) are checked separately. The angles describe prepared prestages, with the same positive coupling in the two trials. No step here derives a clock from an unprepared orbit.

### Can the native map actually see such phases?

Yes for one prepared step. At the M3 settings $\epsilon=1/20$, $g=1/5$, $k_i\ge1$, prescribe any complex prestage $v$ with $|v_i|\le1/5$. To solve for an input $x$ iterate

$$
T_i(x)=\frac{v_i-g\sum_{j\ne i}x_j+\epsilon |x_i|^2x_i}{1-2g+\epsilon k_i}.
$$

On the closed maximum-norm unit ball, the numerator has modulus at most $1/5+2/5+1/20=13/20$ and the denominator is at least $13/20$. The cubic has Lipschitz bound 3 there by adding and subtracting $|x|^2y$ and applying the reverse triangle inequality. Thus $T$ maps this ball to itself with Lipschitz bound $(2/5+3/20)/(13/20)=11/13$. Its fixed point realizes the prescribed prestage. Uniqueness is only claimed in this ball. [The preparation proof](Preparation.lean) uses the actual native prestage and proves existence and uniqueness on this ball for every real well triple with $k_i\ge1$. The Lean formula multiplies numerator and denominator by 20.

The [numerical replay](evidence.py) independently prepares six odd indices, both spins and 360 third phases per index. Across 4,320 configurations the largest prestage error was $1.67\times10^{-16}$, and the normalized signed responses ranged from approximately 0.585786 to 3.414214. They attain both edges of the predicted interval to rounding precision. Each input is prepared anew.

### Does the native update select these spins?

There is no universal selection. The kicks sum to zero, so a nonzero kick triple contains both signs. This alone supplies no 4:3 frequency ratio. Under $0<\lambda<1/2$ the kicks have magnitude less than one radian, too small to identify either 90° or 120° directly with a single synchronization kick. The prestage can also change phase.

The exact Paper G M3 launch has zero first kicks. Its three Fourier phases are 120° apart, and the prestage multiplies each component by a positive real factor because the sum of components vanishes. Paper G's fixed-parameter capture and full-state lift establish convergence to a two-cycle. A fixed state-only observation on that cycle repeats after two steps, incompatible with a 30° advance per update. A continuous bearing defined at both limiting states cannot approach a nontrivial twelve-step rotation either, since its two-step discrepancy must tend to zero. A singular observer, a counted history or a different orbit requires separate analysis. No general existence claim about other orbits follows here.

## The growth exponent

[Paper 003, p. 4 of the construction note](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/main/notebook/003_TriOcta_violations/output/pdf/003_Collapse_construction.pdf#page=4) uses $\dot\kappa=A\kappa^p[1+\eta\cos(12\phi)]$ with $p=12/\pi$. For two positive-growth readings at distinct positive scales and fixed coefficients, any whole multiple of 30° leaves the bracket identical. The endpoint logarithmic slope is exactly $p>11/3$. This applies to both beat choices from a common zero sampled at integer times. Lean checks the logarithmic relation directly.

More generally, a re-timing $ds/dt=r>0$ subtracts $\log r$ from log growth. At matched phase, obtaining slope $q$ requires precisely

$$
\log(r_2/r_1)=(p-q)\log(\kappa_2/\kappa_1).
$$

Demanding $q=11/3$ across all such pairs requires a scale-dependent rate proportional to $\kappa^{12/\pi-11/3}$ on that phase class. A constant change of clock speed cannot supply it. This is a diagnostic for a proposed mechanism. No such rate has been derived. Unmatched-phase local slopes are a different measurement.

## Verification

Use Windows Command Prompt in this folder with the [kernel Lean dependencies](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/main/lean) built, including TriOctagon.Native. The scripts detect the kernel under the checkout or as a sibling checkout. Alternatively pass its lean directory explicitly as the first argument to recheck.cmd.

~~~cmd
conda activate torment
recheck.cmd
~~~

Lean 4.37.0-rc2 checks [six supplied statements](Forward11.lean) unchanged plus 33 additions. The [audit](Audit.lean) lists all 39. Run python -I -B evidence.py to rerun just the numerical cases. The compiler checks the contraction and native response algebra, clock arithmetic, two-step readout obstruction and log-law identities. The phase-window interpretation in degrees, existing capture result and numerical trajectories are separate from those declarations.

For a separate check of the recorded cube angles and the two readings at every integer step, run python -B check_ui.py from this folder. Add --browser to exercise the controls in an offline Firefox profile.
