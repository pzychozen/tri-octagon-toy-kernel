# Can the outer Tri-Octagon remember a turn?

**Follow-up experiments** · [Twin faces and an unknown bearing](mirrored/README.md) · [Resetting the sender and returning the message](return/README.md) · [Three panel directions and a late return](panels/README.md) · [Seven instruments in TriOcta Lab](../../TriOcta_Lab/PORTAL_GATE.md)

[Interactive results](viewer.html) · [Recovery preview](recovery.png) · [Phase preview](orientation.png) · [Supplied question](Research_042_044_Portal_Gate_Test.md) · [Methods and reproduction](METHODS.md) · [Research notebook](../../START_HERE.md)

**Yes, for a finite time in this isolated model.** The outer receiver B could identify which way the inner sender A had turned from one current sample, even though B's accumulator was disabled before preparation and stayed disabled. At 60 free updates, the strongest result in the historical-sender test came from reading shell position and velocity together. Both remained dynamical state variables with their original inertia and damping.

**A second effect depended on the arrangement of B’s three oscillators.** Spreading two starting phases in opposite directions let a temporary gain change leave a tiny collective turn after the channels aligned again. Mirroring the spread reversed that turn. Knowing a difference survives and reading its sign without the starting orientation are separate tests.

These results apply to a one-way intervention built from the historical [042 portal](../README.md), [043 finite-panel geometry](../../043_Monster_Cube/inner_gate/README.md) and [044 measurements](../../TriOcta_Lab/HARMONICS.md). The two-size Observatory, native kernel, saved runs and heartbeat work are unchanged.

## 1. Did the turn reach B?

A received a common phase turn of +0.025 or −0.025 rad at 28.5°. B received only the existing two portal inputs. At scale 0.84 and 0.5° per update the window comprised 28.5°, 29°, 29.5°, 30°, 30.5°, 31° and 31.5°. We removed A before the 32° update. B ran alone even when the prescribed geometry would have reopened. Each pair also had an unturned twin.

For the historical sender and clamped B, all 512 held-out pairs differed at cutoff. The median peak gap in donor proximity was $5.21\times10^{-5}$. The donor's bounded norm agreed within $2.23\times10^{-16}$. The phase turn acts through A’s signed product, shell drive and proximity. Inputs are sampled before the update. **One open tick failed to transmit the phase turn.** The proximity changed only after that first update.

| A during phase writes | B | Pairs with an input difference | Pairs with a B difference at cut |
|---|---|---:|---:|
| Historical smoother | Historical smoother | 512/512 | 512/512 |
| Historical smoother | Clamped | 512/512 | 512/512 |
| Clamped | Historical smoother | 0/512 | 0/512 |
| Clamped | Clamped | 0/512 | 0/512 |
| Instantaneous signed product | Clamped | 512/512 | 512/512 |

Here a difference means at least one observed component above $10^{-12}$. With both accumulators clamped, an independent ±1% norm change still reached B in 512/512 pairs. The failed phase write has a precise explanation. A common phase turn preserves the norm. Without any signed product in the shell drive, A's two signs have the same proximity as well. Neither scalar can distinguish them.

The instantaneous variant sends the current bounded signed product to the shell without smoothing. This is an explicit change to the experimental sender law. It tests a phase route with no accumulator on either side. [All nine memory settings and two messages](write_check.csv) · [Gate timing](timing.csv)

## 2. Did B alone retain readable information?

The first linear decoder did poorly in the historical A, clamped B test. It scored 53.47% at cutoff and 51.37% at lag 60. A decoder using the simultaneous unturned twin scored 100% at lag 60. That is an assisted comparison. A freely evolved saved copy scored only 50.88% at the same lag.

I then used nearby labelled calibration examples to identify the sign from the geometry of the current state. I froze that rule on 256 calibration pairs and generated **512 fresh pairs** for the second test. The reader knows the lag and B’s own current counter residue. It never sees the sender, twin, saved B, write inputs or cube angle. All four continuous inputs are B's present norm, log amplitude ratio, shell position and shell velocity. Each pair includes both signs. Unresolved predictions count half.

| Free updates | Historical A, clamped B | Shuffled control | Instantaneous A, clamped B | Both clamped, phase | Both clamped, norm |
|---:|---:|---:|---:|---:|---:|
| 0 | 90.43% | 50.59% | 99.41% | 50% | 100% |
| 1 | 90.33% | 50.49% | 99.71% | 50% | 100% |
| 4 | 90.23% | 50.78% | 99.80% | 50% | 100% |
| 16 | 90.43% | 50.59% | 99.80% | 50% | 100% |
| 60 | **90.48%** | **50.63%** | **99.71%** | 50% | 100% |
| 128 | 50% | 50% | 50.98% | 50% | 100% |
| 256 | 50% | 50% | 50% | 50% | 50% |

At 60, the historical A case had 926 correct, 97 wrong and one unresolved prediction. Its conservative 95% interval across independent pairs is 84.48–96.48%. At 128 and 256 all 1,024 signs were unresolved. At 60 the median position and velocity differences were only $4.97\times10^{-11}$ and $5.89\times10^{-11}$. By 128 both maxima were below $10^{-13}$. A high clean score does not imply a large or stable signal.

| Clean information supplied at lag 60 | Historical A | Instantaneous A |
|---|---:|---:|
| Position alone | 53.96% | 77.78% |
| Velocity alone | 53.91% | 69.24% |
| **Position and velocity together** | **88.53%** | **98.44%** |
| Oscillator norm and log ratio | 49.76% | 69.63% |
| Position, velocity and norm | 90.48% | 99.71% |
| All four | 90.48% | 99.71% |

This is the most useful connection to the earlier work. Two nearly uninformative scalar readings can jointly locate B on a sign-dependent trajectory. The log ratio added no measurable improvement here. The one-coordinate scores include many unresolved cases. These tests establish sufficiency for the tested decoder and distribution. They cannot prove global minimality.

**Sensitivity.** Adding independent Gaussian readout noise with standard deviation $10^{-10}$ reduced 90.48% to 61.96%. At $10^{-9}$ it gave 53.03%. Adding noise to initial shell position and velocity instead gave 90.43% at $10^{-8}$, 66.85% at $10^{-7}$ and 50.83% at $10^{-6}$. Noise uses the numerical units of each coordinate. The clean experiment has no ongoing process noise.

[Local scores and counts](local_scores.csv) · [Linear, twin and saved scores](scores.csv) · [Unthresholded separations](separations.csv) · [Replay and shuffle controls](controls.csv)

## 3. Where was the trace?

At the cut I restored everything from the unturned twin except the stated carrier. This causal test uses privileged access at the intervention. The reported values are median absolute differences between the two signs across 128 held-out pairs in the historical A, clamped B case.

| Kept at the cut | Norm gap at lag 60 | Position gap | Velocity gap |
|---|---:|---:|---:|
| Full B | 4.56e−11 | 5.03e−11 | 5.90e−11 |
| Norm alone | 4.56e−11 | 1.84e−13 | 1.43e−13 |
| Relative amplitudes alone | 5.66e−15 | 0 | 2.26e−17 |
| Phases alone, aligned B | 0 | 0 | 0 |
| Position and velocity alone | 0 | 5.03e−11 | 5.90e−11 |
| All restored | 0 | 0 | 0 |

The shell carried most of the useful joint signature. The oscillator norm retained a parallel, decaying difference. In the clamped receiver the free shell difference follows

$$
\binom{\Delta h'}{\Delta v'}=
\begin{pmatrix}0.7&0.8\\-0.3&0.8\end{pmatrix}
\binom{\Delta h}{\Delta v}
+0.05\binom{1}{1}\Delta z_{\rm inst}.
$$

The homogeneous eigenvalues have modulus $\sqrt{0.8}\simeq0.8944$. The slowest aligned radial multiplier near the settled state is about 0.8893. The shrinking difference rotates in the position–velocity plane. A fixed coordinate can lose contrast while the pair remains informative. The phase-space signature comes from the inherited state update. The experiment adds no decoder feedback or scalar retention coefficient.

## 4. Changing the internal arrangement

Before the first gated update I turned B’s three complex channels by $(+\beta,0,-\beta)$ with $\beta=0.30$ rad. This leaves its norm, individual magnitudes and initial signed product unchanged. I replayed the same two delivered numeric inputs for the straight and mirrored arrangements. This keeps timing and input strength fixed.

| Input to A | A mode | Median signed phase difference at 256, +0.30 | Mirrored −0.30 |
|---|---|---:|---:|
| Phase | Historical | +2.23e−11 rad | −2.23e−11 rad |
| Phase | Instantaneous | +1.37e−9 rad | −1.37e−9 rad |
| Norm | Clamped | −2.45e−7 rad | +2.45e−7 rad |

For straight B the median absolute gaps were below $2\times10^{-16}$ rad. In the tilted historical-sender case, keeping just the common phase at cutoff preserved $2.22\times10^{-11}$ rad at 256. Removing that phase and keeping everything else left about $3.68\times10^{-14}$ rad. Relative phases alone depend on which channel defines the reference. I also used the phase of the sum as a symmetric reference. At 256 the surviving signal is a common rotation. The relative phase differences and amplitude shares have converged to numerical precision.

For a fixed prestate $x$, let $S'$ sum the three next channel values, $a$ be the incoming gain and $k=(1,1.08,1.24)$. Wherever $S'\ne0$,

$$
\frac{\partial\arg S'}{\partial a}=0.05\operatorname{Im}\frac{\sum_i k_i x_i}{S'}.
$$

For aligned channels the fraction is real. With a spread and unequal coefficients it can have an imaginary part. After disconnection the oscillator map commutes with common rotation on these regular states. That gives a direction in which the trace can survive even while the shape relaxes. The [55-digit calculation](precision.csv) restarted from the saved preparation of pair 410, evaluated the write anew and followed B for 4,096 free ticks. Its historical-sender phase gap was $2.37408744\times10^{-11}$ rad at 60, 256, 1,024 and 4,096. This is a finite-time check on a single pair.

**Can the long trace be read without a twin?** With the original broad initial bearings the single-sample phase reader scored 50% at 256. A new controlled preparation narrowed A’s initial offset to ±0.001 rad and fixed B's initial bearing. With synchronized counter residues, instantaneous A and clamped B, B’s phase alone scored 100% at lag 256, with no per-trial reference. It fell to 75.88% for $10^{-9}$ rad of initial B jitter and 52.05% at $10^{-8}$. Independently varying the counter residues gave 50% even at zero jitter. Historical A scored 55.57% with clean matched counters, within the conservative uncertainty band around chance. The norm control with both accumulators off reached 100% with either counter scheme under clean preparation.

This late result depends on a shared preparation convention. A common rotation is indistinguishable from an unknown initial bearing if the only late observation is the resulting phase. There is no demonstration here of robust, reference-independent long-term sign recovery.

[Angle sweep](tilt_sweep.csv) · [All layouts](layout_summary.csv) · [Transplants and channel swaps](transplants.csv) · [Late decoder](layout_scores.csv) · [Registration and jitter](registration.csv)

## 5. What the cubes contributed

The binary gate selected the seven updates. Replacing the geometric test with the identical sequence of delivered inputs reproduced B exactly. Holding the 28.5° pose with flag 2 or the 31.5° pose with flag 14 gave identical histories through the binary interface. A blocked link and scale 0.78 gave no difference. The gate does not pass the flag identity.

**The evidence supports a timing role for the spinning cubes, transient storage in B's existing shell dynamics, and an arrangement-dependent conversion into common phase.** No experiment here shows the prescribed spinning motion storing A's sign by itself. Coupling through individual flags would be a new experiment.
