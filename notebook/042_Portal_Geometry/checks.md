# 042 · Equations and audit trail

[Review](README.md) · [Hashes](sources.csv) · [Paper](originals/Portal_Geometry_Shell_Lattice-1.pdf) · [Original system](originals/portal_geometry.py) · [Original sweep](originals/stability_map%281%29.py)

All three supplied files match the SHA-256 values in section 5 of the [earlier Phase 3V verification](../../../reconstruction/CODEX_PHASE3V_PORTAL_AND_12RING_VERIFICATION_v0.1.md). That work distinguishes the historical engine, the separate 12-ring lift and the native kernel. The [variant ledger](../../../verification/phase3v_portal_12ring/PORTAL_FEEDBACK_VARIANT_LEDGER_v0.1.md) records the unavailable phase variants. I have used only the archived historical engine here. The earlier [state archaeology](../../../reconstruction/recursive_state_archaeology/RECURSIVE_STATE_ARCHAEOLOGY_I.md) identified the feedback path from portal memory through the shell. Research 042 adds directed perturbations, matched replay and disconnection measurements.

## Historical observations

The March paper’s sections 2–6 supply the premises. Where some glyphs in the PDF are missing or ambiguous, the code fixes executable signs and thresholds. A tick is one discrete update. Changing dt in the script only changes the time label. The system burns in for 500 independent updates and resets both shell positions to half the target, with zero velocity. The original run method records machine readings before each update and center quantities after it. [Aligned history](default_aligned.csv) samples both after each update. The [sweep](sweep.py) preserves the scan’s own pre-update convention.

### Cancellation and the center

With $J=\mathrm{Im}(\Omega_0\bar\Omega_1\Omega_2)$ and $\kappa=\|\Omega\|$, the scripted measurements are

$$
T=1-\frac{|J_A+J_B|}{|J_A|+|J_B|+10^{-12}},\qquad
E_c=(\kappa_A+\kappa_B)T p_Ap_B .
$$

Thus $T=1$ for an exact conjugate pair, including when both J values vanish. The same score occurs in all three cases of shell escape. The formula gives a weighted center diagnostic. It contains no independent energy balance or measured current. The paper’s $C=\rho_A\rho_Bp_Ap_B$ also omits coupling strength and may be positive when both links are absent.

[Baseline controls](baselines.csv) use the original spring 0.30, damping factor 0.8 and width 0.5. These means cover the last 1,000 ticks of 6,000.

| α | Mutual strength | Mean J_A | Mean h_A | Mean h_B | Mean E_c | Population SD of E_c |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| .03 | .10 | .19373928 | .501502 | .460922 | 3.645656 | .000554 |
| 0 | .10 | .19247383 | .501391 | .461033 | 3.637767 | .000552 |
| 0 | 0 | .19247383 | .508113 | .454311 | 3.633348 | .000459 |

The default has mean norm sum 3.653121 and mean gate product .997957. The paper’s quoted 3.6458 is close to the observed mean. The center reading oscillates slightly. The tabulated 3.548 without amplitude feedback corresponds to the zero throat spring slice. With α = 0, the other shell can still affect the restoring force through mutual coupling.

The center’s discrete label is thresholded on proximity-weighted κ, with a shift at center J beyond ±.05. The individual machines use z thresholds ±.3. All three runs gave s5 throughout. For the default, the maximum observed norm of $\mathrm{Re}\,\Omega_A\times\mathrm{Im}\,\Omega_A$ was $1.57\times10^{-16}$. Opposite J can coexist with vanishing intrinsic cross product.

### What the paired symmetry guarantees

Write $F(\Omega;m)$ for one historical oscillator step with a real common gain modulation m. Conjugation commutes with this step whenever the mean direction is regular. If B starts as A’s conjugate, the two norms agree, both gains use the same product $p_Ap_B$, and both receive the same modulation. Induction gives conjugate oscillator vectors even though their shells can differ. $J_A+J_B=0$ follows at every tick. The sign of either member is a separate question.

An [uncoupled example](birth_sign.csv) using the original default engine and $\Omega_A=(1,i,1)$, $\Omega_B=\bar\Omega_A$ gives $J_A=-1,-0.23813026,+0.02813088,+0.14334009$ at ticks 0 through 3. B is exactly opposite. This refutes preservation of the birth sign for arbitrary initial triads. It leaves the empirical claim about the settled source family intact.

### Shell target and scan

For the paper’s $h=(4m-3n)\ln 2+t$, shifting $(m,n)$ by $(3,4)$ fixes h for any t. A bare swap of m and n at fixed t changes h by $7(n-m)\ln 2$. A simultaneous sign reversal preserves h at fixed t on the balanced line. The simulated machine stores h and velocity, with no m or n history. Its explicit 12-position counter advances in the same direction on both sides. The source comment $42=2(3\times8)$ is an arithmetic slip. Two lots of 24 give 48. There is no encoded count of 42 sites in this program.

Both the gate and restoring forces use offsets $d_i=h_i-h_*$, with $h_*=\ln\varphi$. Substituting $h_i+c,h_*+c$ leaves the offsets unchanged. The [translation check](baseline.py) shifted the already initialized shells and target together to put the target at ln 2. Across 3,000 updates the maximum absolute difference in the center score was $8.89\times10^{-16}$ or less and the oscillator coordinates matched exactly. Resetting to half a different target would change the initial offsets.

The three 35-cell slices share the same seven points at α=.03, mutual=.10 and damping=.8. The scanner checks 3,000 ticks per slot and uses the last 1,000 for classification. Results by slice were 35, 35 and 32 stable. [Original slots](sweep_slots.csv) and [distinct settings](sweep_unique.csv) retain all metrics. Of the latter, 88/91 = 96.70% were stable. This is a count on selected slices, with one starting pair. At α=.03 and damping=.8 the three (throat, mutual) failures are (0,0), (.02,0) and (0,.02). The middle one has bounded mean offsets around .405, outside the .3 tolerance. “Escape” therefore need not imply unbounded motion.

The sweep assigns −1 when the late standard deviation of J_A is ≤10⁻¹². Seven zero-α settings and two escaping settings use this branch. Direct sign and cancellation checks still hold for every recorded tick. The code requires correlation below −.95, both sign fractions above .95, both shells within .3 for more than half the window, mean E_c above .1 and coefficient of variation below .1 for STABLE.

## Which part of phase is visible?

At the beginning of a tick, the historical B receives

$$
m_B=\alpha p_Ap_B(\rho_A-1/2),\quad
f_B=-(k_t+k_m p_A)(h_B-h_*),\quad
p_i=\exp[-(h_i-h_*)^2/(2w^2)],\quad \rho_i=\kappa_i/(1+\kappa_i).
$$

After the oscillator updates, each side advances the 12-position counter and computes

$$
M^+=0.99 M + 0.01\,J^+/(1+|J^+|),\quad
z^+=\varphi^{-1}\rho^+\cos(3(\theta^+-.244))+M^+,\quad
v^+=.8v+.05z^++f,\quad h^+=h+v^+.
$$

Here M denotes z_mem. The counter angle θ in this equation is distinct from the oscillators’ common complex phase. For a uniform complex rotation of A the product $\Omega_0\bar\Omega_1\Omega_2$ rotates once. J generally changes. Even for an unchanged first norm, the new M changes the shell, so p can reach B on the next tick. A radial change already affects the first input. [Path comparisons](route_checks.csv) hold each incoming quantity at the control value in turn. A +.05 rad rotation changed B’s norm by −6.8784 × 10⁻⁷ at tick 64. Allowing only A’s proximity to vary in both paths gave −6.8578 × 10⁻⁷. Varying only A’s bounded norm gave −2.0668 × 10⁻⁹. These controlled replays isolate input paths. Nonlinearity precludes assuming exact additivity.

A different symmetry gives a blind direction. Define $R\Omega=-\bar\Omega$. For $Q=\Omega_0\bar\Omega_1\Omega_2$, $Q(R\Omega)=-\bar Q$, so $\mathrm{Im}\,Q$ stays fixed. The real graph and radial updates commute with R. When individual phases are defined and the circular mean is nonzero, the mean unit phasor also transforms under R, so the alignment update commutes with it. Holding A’s scalar state initially fixed, its norm, J, memory, shell and p remain identical by induction. B therefore receives identical inputs for the reflected and original A. The test covers both a fresh start and an aligned start. [512-tick comparison](reflection.csv) · [First differences](receiver_trace.csv)

## Retention protocol

1. Use independent rotations on the source seed and its conjugate before burn-in. Settle the pair for 3,000 coupled ticks. The 8 × 8 grid uses eight offsets from −.06 to +.06 inclusive, adding the donor offset and subtracting the receiver offset. Both ±.05 rad messages occur for every pair. Change A once and leave both paths live for 64 ticks. Signed labels are independent of B’s preparation. The open B replay matches the live source step exactly during writing.
2. Substitute the unturned A’s time-matched ρ and p for all subsequent ticks. Compare with this same replay throughout, and with both signs from the next donor in cyclic order paired equally with each assigned sign. For the latter, change to the same control at 64. This removes any new message-specific input while retaining common drive. [Trials](pair_trials.csv) · [Scores and three comparison thresholds](pair_scores.csv)
3. Decode B’s origin using the nearest independently prepared reference angle of its complex sum. Estimate the donor sign from changes relative to B before the turn, measured at matching clock phases. Use the negative sign of the norm, shell and log ratio changes and the positive sign of the memory change. The log ratio is $\ln(|\Omega_2|/|\Omega_0|)$, with nonzero amplitudes throughout. Its sign and the shell response both reversed four ticks after the replay switch in all 128 trials. A fixed decoder got every one wrong then. That pattern preserves directional information when the delay is known. The memory sign stayed consistent. Counts of ties are separate, with half credit only in the score column.
4. In the fresh [disconnect experiment](disconnected_trials.csv) change A by ±.025 instead. Use donor offsets (−.044, .003, .047) and receiver offsets (−.052, −.019, .018, .054). Start at 0, 1, 2 or 3 ticks after settling. The 3 × 4 × 4 × 2 cases use the same 64-tick writing period. Then set both incoming terms to zero, retain B’s own throat spring and advance B alone. Compare the raw pre-turn reference with a twin that experienced no turn and disconnected on the same schedule. [Counts](disconnected_scores.csv)
5. A follow-up [receiver-only reference](clock_trials.csv) uses the same 96 cases. Save all of B’s state between one and four ticks before A turns. Initialize a free copy from that snapshot at the instant of disconnection and advance it for the elapsed delay. This exploits approximate recurrence in the prepared orbit. The cosine of the triple counter angle repeats every four ticks. With age four the maximum disagreement in M between the free copy and the no-turn twin at lag 256 was 5.56 × 10⁻¹⁷ or less. [Results by snapshot age](clock_scores.csv). The references and thresholds are analysis choices, not measured hardware precision.
6. At an absolute threshold of 10⁻⁹ the free-copy memory difference resolves all 96 signs at lag 256 and none at lag 512. This brackets the change in readability at the sampled times. No continuous lifetime is inferred. A readout requiring a saved receiver state is different from one requiring just the present state. No training or fitting was needed for the sign rules. All cases use the same radial seed family, deterministic arithmetic and an explicit smoothed memory variable.

### What sustains the tail?

In the +.05 rad default replay experiment, compare B against its unturned counterpart at lag 256. Its shell difference is 5.09 × 10⁻¹⁰. At disconnection, keeping only the memory difference and resetting the rest of B to the control gives 3.81 × 10⁻¹⁰. Resetting only memory once gives 1.28 × 10⁻¹⁰ because the still-changed oscillator updates refill it. Forcing the previous memory to match the control before every subsequent update leaves a shell difference below 10⁻¹⁶ at that lag. These are separate interventions, with no assumption of superposition. [Ablation trajectories](memory_ablation.csv)

## Reproduce

From this directory in Command Prompt, use the following commands. The originals stay unchanged. The sweep helper adapts three table header strings in memory for Python 3.11 and records diagnostic fields. It retains the historical update and classification logic. The numerical checks and plots require NumPy and Matplotlib.

~~~bat
conda activate torment
python -B baseline.py
python -B sweep.py
python -B probe.py
python -B reflection.py
python -B disconnect.py
python -B clock_reference.py
python -B figures.py
~~~

The final script checks hashes, counts, controls, paired rows and the stated 256/512 comparisons before drawing both figures. The notebook stores ticks throughout. These experiments change neither the historical files nor the lab.
