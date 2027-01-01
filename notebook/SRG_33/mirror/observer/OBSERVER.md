# What a record of Fourier powers leaves undetermined

**Verdict.** A fixed column can distinguish two waves that agree in *every modal power at every update*. A column carried by the wave gives the same reading for the two waves. The distinction is already present at the initial step.

## Which symmetry survives the dynamics?

Use a real periodic grid with unitary DFT, negative exponential convention and signed frequency representatives. Write $p_k=|\widehat f_k|^2$. For fixed shells let $S$ be total shell energy and $W$ its first radial moment. Consider the update

$$
\Psi=\frac{W}{\varepsilon+S},\qquad
\widehat{G(f)}_k=-\rho_k^2(1+\beta\tanh(\Psi/L))\widehat f_k,
$$

$$
b=\alpha_t\left[f+\Delta t\,G(f)+\kappa\tanh(D_t(f)/d)\right],\qquad
f^+=\frac{e^L b}{\sqrt{\varepsilon^2+\operatorname{mean}_k|\widehat b_k|^2}}.
$$

Here $L,d>0$, $\beta\ge0$, $\varepsilon\ge0$, the radius is even under frequency reversal, and all denominators must exist. For $T_h f(p)=f(p-h)$ the DFT acquires the phase $\exp(-2\pi i\sum_j k_jh_j/N_j)$. The complete powers determine the circular autocorrelation by Fourier inversion. They lose the translation. This static ambiguity is classical. [Yagle, §II.B](https://web.eecs.umich.edu/~aey/phase/pdffiles/phase.pdf#page=1)

If $\alpha_t$ is unchanged by translation and $D_t$ commutes with it, $\Psi$ and the Fourier multiplier agree for both inputs. The multiplier commutes with $T_h$, pointwise tanh commutes with the site permutation, and the final scalar depends only on the power of the translated intermediate field. Thus $(T_h f)^+=T_h f^+$, proving the history claim by induction with the **same** shift each step. With prescribed $\alpha_t$ and $D_t(f)=\Psi f$, global sign and inversion $p\mapsto-p$ also survive by oddness and real conjugate symmetry. A feature pinned to a specified column can break translation symmetry.

**Equal powers at one time need not give equal powers next.** Repeat $(1,0,0,0)$ and $(1,1,1,-1)/2$ constantly along a second axis. All four coefficients of each unnormalized one-dimensional DFT have modulus one. Write $u=\Psi/d>0$. The nonlinear injection with $D_t=\Psi f$ adds a multiple of the field, respectively $\kappa\tanh u$ and $2\kappa\tanh(u/2)$. The latter is larger for $\kappa>0$. For a positive small step the gains at DC and a nonzero active mode are distinct and positive. Adding those two different constants changes the ratio of gains, which survives scalar normalization for $\alpha_t\ne0$. In contrast, with $\kappa=0$ and prescribed modulation, the powers evolve autonomously for all defined steps.

## What moves when the reference moves?

On a $24\times24$ grid with angular spacing $2\pi/24$, use

$$
f_j(x,y)=3\cos(4x+j\pi/3)+2\cos(4y),\qquad j=0,1.
$$

Increasing $j$ by one shifts the wave **left** by one cell. For column $m$ at $x_0=2\pi m/24$, evaluate this chosen trigonometric polynomial at $y=iw\log 2$. This supplies an additional readout

$$
H_a(w)=2a+2\cosh(w\log16),\qquad
a=\tfrac32\cos((m+j)\pi/3)=\frac{\Re(e^{4ix_0}\widehat f_j(4,0))}{24}.
$$

One signed projection of one complex mode suffices for this family. Equivalently, $a$ is half the column mean. The DFT powers omit this phase reference. Only $m+j$ enters, so following the field means $m=-j$ relative to the initial origin. The six residues give $a=1.5,0.75,-0.75,-1.5,-0.75,0.75$.

With $z=16^w$, zeros satisfy $z^2+2az+1=0$. For real $a$, both roots have unit modulus iff $|a|\le1$, by conjugacy and product one inside the interval, double roots at the endpoints, and unequal real reciprocal roots outside. They are simple away from the endpoints since $dz/dw\ne0$. The coordinate $s=w+1/2$ places the reflection at $1/2$ by choice. One period $0\le\Im s<2\pi/\log16$ gives the following rounded values.

| Wave $j$ | Column $m$ | $a$ | Zeros in the display coordinate |
|---|---|---|---|
| 0 | 0 | 1.5 | $0.152879+1.133090i,\ 0.847121+1.133090i$ |
| 1 | 0 | 0.75 | $0.5+0.872419i,\ 0.5+1.393761i$ |
| 1 | −1 | 1.5 | $0.152879+1.133090i,\ 0.847121+1.133090i$ |

Even the full sampled grid requires an interpolation convention. Adding $c(\cos(24y)-1)$ changes no samples. At either tested pair of zeros this adds $c(\cosh(24w\log2)-1)$, nonzero for $c\ne0$ because neither quadratic has a sixth root of unity. The stated polynomial removes this ambiguity explicitly. These are zeros of an auxiliary readout. No conclusion about an arithmetic zero follows.

## Amplitude and the two regularizers

For real $c$ wherever defined,

$$
\Psi(cf)-\Psi(f)=
\frac{\varepsilon(c^2-1)W}{(\varepsilon+c^2S)(\varepsilon+S)}.
$$

Fixed positive $\varepsilon$ breaks exact scale invariance when $W\ne0$ and $|c|\ne1$. At $\varepsilon=0$, nonzero rescaling preserves the spread for $S>0$. Neither statement establishes scale invariance of the nonlinear update. For input mean power $Q$ the normalization outputs mean power $e^{2L}Q/(\varepsilon^2+Q)$. At positive $\varepsilon$ this is strictly below $e^{2L}$, including zero input. At $\varepsilon=0$ it equals $e^{2L}$ for $Q>0$ and fails at $Q=0$. The first denominator adds a power floor, the second uses the square of an amplitude floor. Changing DFT normalization requires tracking both.

## Relation to earlier observation models

- The author's [geometric account](https://github.com/pzychozen/trioctagon-physics/blob/ca22652dc000ca2b16419c1af4167918eab1ae94/papers/GEOMETRIC_ORIGINS_AND_NORMALIZATION/publication/v0.2/history.tex#L21-L26) changes the reference after forming the overlap. It supplies motivation but no prescribed torus column.
- [Paper E, equation (2)](https://github.com/pzychozen/trioctagon-physics/blob/ca22652dc000ca2b16419c1af4167918eab1ae94/papers/PAPER_E/v0.1.1/PAPER_E_Z_MANIFOLD_v0.1.1.md#L57-L76) separates the clock angle from native phase. [Z-METHOD, §4](https://github.com/pzychozen/trioctagon-physics/blob/ca22652dc000ca2b16419c1af4167918eab1ae94/docs/methods/Z_MOTION/v0.1/manuscript/NOTE.md#L97-L125) changes observer settings at the same state. Its scheduled observer need not track a wave.
- [Temporal moments and phase origin](https://github.com/pzychozen/trioctagon-physics/blob/ca22652dc000ca2b16419c1af4167918eab1ae94/SRG_REDISCOVERY/PAPERS/COMPACT_TEMPORAL_ENCODINGS/publication/v0.1/foundations.tex#L51-L71) rephases a temporal coefficient when moving the time origin. The column experiment uses a spatial origin.
- [NRG](https://github.com/pzychozen/trioctagon-physics/blob/ca22652dc000ca2b16419c1af4167918eab1ae94/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/observables_closure.tex#L190-L236) proves regular native coherence closure with an explicit zero-prestage exception. [PHASE](https://github.com/pzychozen/trioctagon-physics/blob/ca22652dc000ca2b16419c1af4167918eab1ae94/papers/PHASE_RECONSTRUCTION_AND_STATIONARY_SUPPORT_AXES/publication/v0.1/manuscript/reconstruction.tex#L3-L36) reconstructs the coherent triad history given the initial common phase on its [invariant domain](https://github.com/pzychozen/trioctagon-physics/blob/ca22652dc000ca2b16419c1af4167918eab1ae94/papers/PHASE_RECONSTRUCTION_AND_STATIONARY_SUPPORT_AXES/publication/v0.1/manuscript/setting.tex#L12-L44). Spatial translation instead multiplies each Fourier mode by its own character.

## Reproduction

Run [observer_checks.py](observer_checks.py) with Python 3.10+ using only the standard library. It uses a direct separable DFT for observation and real-space convolution for the update. The test uses exact isotropic radii, $\alpha=L=1$, $\beta=0.5$, $d=2$, $\kappa=0.05$, $\Delta t=0.002$ and $\varepsilon=10^{-6}$. The [recorded run](observer_results.txt) gives maximum modal discrepancy below $2\times10^{-15}$ relative to peak power over 25 snapshots. Pinning the injection to column zero produces a relative gap of $0.00105$ after one step. The numerical comparisons illustrate the exact arguments. For an independent restriction on shift correlations see [the phase measure test](PHASE_MEASURE.md).
