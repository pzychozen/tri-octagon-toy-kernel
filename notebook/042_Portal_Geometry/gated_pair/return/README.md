# Can a reset sender read its message back?

[Later experiment with a joint reading of both outer faces](../panels/README.md). The original two-link result below remains the baseline.

**Yes for a short interval. The long-lived outer phase was inaccessible through the clamped portal.** At 3° per update, synchronized counters and center sampling, a ±1% norm message passed out, survived 19 closed ticks and came back to a freshly prepared inner pair. All 1,024 signs were classified correctly, including on a second cohort with the rule frozen. At 0.5° the next opening came 113 ticks later. All inner decisions were unresolved. At 4,096 free ticks the outer pair could still identify every sign from its own relative phase.

[Lab guide](../../../TriOcta_Lab/PORTAL_GATE.md) · [Twin-face reference](../mirrored/README.md) · [Delay sweep](scores.csv) · [Constant spins](spin.csv) · [Frozen repeat](../holdout.csv)

![The four-face experiment with a constant spin](../../../TriOcta_Lab/PortalGateConstantSpin.png)

## Protocol

The existing inner and outer cubes each provide faces A (6, 5, 3) and B (1, 2, 4). We assign four new independent 042 triads to these vertices for this experiment only. Each pair starts with mirrored ±0.30 rad offsets around a common unknown bearing. Bearings are independent across cubes and the reset. All four accumulators are clamped to zero throughout. Each setting has a new calibrated scalar rule, using the [same split and classification procedure](../mirrored/README.md). No sign information is supplied through the spin schedule, counters or reset.

1. Multiply both inner triads by $1\pm0.01$. Through a strict crossing of panel 0, send inner A to outer A and inner B to outer B. Each pair of faces has one directed 042 link. The phase control instead rotates both sender triads by ±0.025 rad.
2. Remove the inner states from the evolution. Advance both outer faces freely. At the chosen delay, evaluate $D_o=\arg(S_{OA}\overline{S_{OB}})$.
3. Prepare two new inner states with a fresh bearing and neutral mirrored arrangement. The entire previous state, including position, velocity, phase, magnitude, counter and accumulator, is discarded. Synchronized counters use the common residue at return, independent of sign. Independent counters draw separate new residues. Every positive and negative trial of a pair has an identical reset. The [checks](../../../TriOcta_Lab/tests/portal_gate_checks.mjs) compare the reset states field by field.
4. At the next opening reverse the two links. While open, each donor sends only $\rho=N/(1+N)$ and $p=\exp[-2(h-h_*)^2]$. The recipient gain is $0.03\,p_d p_r(\rho_d-0.5)$, and the extra spring force is $-0.1(h_r-h_*)p_d$. No differential angle, sign, saved oscillator or earlier readout crosses either link.
5. Disconnect again. Evaluate the reset pair's current $D_i=\arg(S_{IA}\overline{S_{IB}})$ at closure and after 256 more free updates. The table reports the latter. Calibration uses 256 pairs, followed by 512 held-out starts with both signs per start. The repeat uses a further 512 and frozen decision rules. Unresolved decisions receive half credit. A score of 50% here usually represents complete abstention.

## Waiting versus spinning

The first experiment keeps seven samples per window at 28.5°–31.5° out and 88.5°–91.5° back. The free interval varies independently. Zero is the immediate return control. With synchronized counters all signs were correct at waits of 0, 1, 4 and 16. At 60, 113, 128, 256, 1,024 and 4,096 all were unresolved. These checkpoints do not establish an exact transition time.

The second experiment advances the angle at **one speed throughout**. At each discrete sample both outgoing and incoming windows are computed directly from the 043 finite-panel crossing test at scale 0.84. The sampling grid either includes 30° and 90° or is shifted by half a step. Here are selected rows.

| ° per tick | Offset | Samples per opening | Closed ticks | Synchronized | Independent |
|---:|---:|---:|---:|---:|---:|
| 0.5 | 0 | 7 | 113 | 50% | 50% |
| 1 | 0 | 3 | 57 | 50% | 50% |
| 2 | 0 | 1 | 29 | 100% | 94.43% |
| 3 | 0 | 1 | 19 | 100% | 93.85% |
| 3 | 1.5 | 2 | 18 | 100% | 93.85% |
| 4 | 0 | 1 | 14 | 100% | 86.33% |
| 4 | 2 | 0 | — | 50% | 50% |

The independently clocked 3° centered case had 898 correct, 126 unresolved and zero wrong. It scored 92.19% on the repeat. A 4° step offset by 2° missed both windows. This is sample timing in a discrete model. It does not establish a universal best angular speed. The constant runs use relative angle in degrees per 042 update, without a physical time calibration.

## Which signal came back?

At wait 16 the synchronized median absolute outer phase gap was about $4.92\times10^{-7}$ rad. The largest difference in available $\rho$ during return was $9.78\times10^{-7}$. The largest inner phase gap after 256 further ticks was only $1.05\times10^{-10}$ rad.

| Synchronized intervention | 16 closed ticks, seven writes | 3° centered | 4,096 closed ticks |
|---|---:|---:|---:|
| Unmodified link | 100% | 100% | 50% |
| Zero both outer collective angles before return | 100% | 100% | 50% |
| Fix return proximity at 1 | 100% | 100% | 50% |
| Fix return bounded norm at 0.65 | 50% | 50% | 50% |
| Block either direction | 50% | 50% | 50% |
| Phase message with clamped senders | 50% | 50% | 50% |

The substitutions are causal probes. The measured portal gaps use the scalars available before a substitution or block. Fixing bounded norm reduced the largest final inner gap at wait 16 to $1.09\times10^{-14}$ rad. Preserving norm alone was sufficient under the tested controls.

**Why the late result makes sense.** When clamped, each donor can undergo an independent global rotation $z_j\mapsto e^{i\psi}z_j$. The oscillator update rotates with it, while its norm, clamped shell drive, position, velocity and proximity stay invariant. Two independent rotations can change the relative phase by an arbitrary amount while leaving all subsequent portal inputs identical. This gives an exact blind direction for the existing channel on the regular trajectories studied here. The actual sign trials can also differ in shape and shell variables. Those differences decay. At 4,096 the maximum available bounded-norm gap was $3.33\times10^{-16}$, proximity agreed in binary64, and the maximum final inner phase gap was $2.22\times10^{-16}$ rad for synchronized counters. This establishes a finite precision limit, without claiming exact equality for the two full trajectories.

**Sensitivity.** At 3° centered, a maximum inner separation of $1.37\times10^{-11}$ rad sufficed on clean preparations. Independent Gaussian reset bearing errors per face of $10^{-12}$, $10^{-11}$ and $10^{-10}$ rad gave 100%, 67.24% and 52.00% on the synchronized repeat. These perturbations use exact rotation equivariance of the clamped states. We supplied no ongoing process noise. The experiment demonstrates a small transient return and internal retention under controlled preparation. It does not establish reliable long-delay restoration.

## Records

[Source](../../../TriOcta_Lab/web/portal-return.js) · [Independent delays](../../../TriOcta_Lab/tests/return_study.mjs) · [Constant schedules](../../../TriOcta_Lab/tests/return_spin.mjs) · [Rules](../../../TriOcta_Lab/web/portal-return-data.json) · [Reproduce](../../../TriOcta_Lab/PORTAL_GATE.md#reproduction).

Cases 0–7 are synchronized, independent, blocked return, blocked outward, clamped phase, angle erasure, fixed bounded norm and fixed proximity, respectively. Each return CSV stores both signs for every pair and wait. [Main case](return_0.csv) · [Independent](return_1.csv) · [Angle erasure](return_5.csv) · [Fixed norm](return_6.csv) · [Fixed proximity](return_7.csv). The delay archive uses seed 42046097 and the independent repeat 77429123. The three preparation streams use consecutive seeds. These are local observer experiments with no changes to native dynamics.
