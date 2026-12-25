# 037 · Evidence and limits

[Review](README.md) · [Paper](Event-Gated%20Export%20of%20Recursive%20Geometry%20into%20Nonlinear-2.pdf) · [Source files and SHA-256](sources.csv) · [Checks](check.py) · [Console results](check_log.txt) · [Figures](figure.py)

## Historical inputs

The [probe runner](../../../kernel_TO/run_triocta_structural_3body_probe.py), [utilities](../../../kernel_TO/triocta_probe_utils.py), [analysis](../../../kernel_TO/analyze_threebody_probe.py) and two run folders named in the local output tree agree with the methods and reported aggregate numbers. The paper does not print those run IDs. These are the matching archives located locally.

| Configuration | Recorded inputs |
| --- | --- |
| [Free](../../../kernel_TO/outputs/threebody_probe/20260130_155130_992ff4c4/config.json) | 20260130_155130_992ff4c4 · [analysis](../../../kernel_TO/outputs/threebody_probe/20260130_155130_992ff4c4/analysis/summary_grav_off.json) |
| [Gravity switch](../../../kernel_TO/outputs/threebody_probe/20260130_155315_b755fe2a/config.json) | 20260130_155315_b755fe2a · [analysis](../../../kernel_TO/outputs/threebody_probe/20260130_155315_b755fe2a/analysis/summary.json) |

The archives specify seed 1234, 60,000 internal rows including row zero, Δt = 0.05, v₀ = 0.20, spawn spread 0.15, twelve sectors, 15° turn threshold, G = 1, softening 0.01 and gravity starting **on** event 400 in the switched run. The runner uses three unit masses. Each external file contains 59,999 steps × 3 bodies = 179,997 rows. The [historical model](../../../kernel_TO/model_core.py) computes the history before the external loop starts. Both internal NPZ files have the same SHA-256. The program checks alignment of each external row with the internal step, time, index, stage and reconstructed trigger. It also checks agreement across the free and switched runs before gravity activates.

The [historical Z reconstruction in Paper E](../../../trioctagon-physics/papers/PAPER_E/evidence/accepted_reconstruction/HISTORICAL_Z_RECONSTRUCTION_v0.1.md) identifies the planar velocity diagnostic separately from host geometry. [Z motion](../../../trioctagon-physics/docs/methods/Z_MOTION/v0.1/manuscript/NOTE.md) distinguishes changes due to state, clock and envelope. No physical clock calibration or 3D opening registration is assumed here.

## Gate and clock

The reset condition from §3.3 and the runner is a stage change **or** a strictly greater than 15° turn of adjacent total Z vectors whose norms both reach 10⁻¹⁰. The initial zero vector gives no angle. A stage change can still trigger the first event. Of 770 resets, four have a stage change, 769 have an eligible turn above threshold and three satisfy both tests. Their union covers precisely 1–770.

There is a geometric reason for the persistent turns in the late part of that interval. The macro vector has form z(cos θ, sin θ, 1), with θ advancing 30° per step. For two nonzero successive scalar factors, the cosine of the angle is

**sign(zₙ zₙ₋₁) (1 + cos 30°) / 2.**

The two possible macro angles are about 21.09058° and 158.90942°. Both exceed 15°. The signed scalar contains cos(3(θ − θ_lock)) and the decaying envelope exp(−γt). The actual test is on total Z, including the chiral contribution. By step 770 the weighted chiral norm is about 3.93 × 10⁻¹⁷. The total norms at steps 770, 771 and 772 are about 1.1012, 0.9613 and 1.0394 times 10⁻¹⁰. Step 772 cannot recover eligibility because 771 is still the previous sample. No later pair qualifies. [Selected samples through 780 plus the endpoint](transition.csv)

## Six-ray criterion and Lemma 1

In Eq. 5 the emitted heading for body b is θ_b = 30°(q + 4b). The circular distance to the nearest fixed 60° ray equals 0° for even q and 30° for odd q. For example, step 1 has q = 1 and gives 30°, 150° and 270°. This is a counterexample to a literal six-ray reading of the lemma on page 8. The code uses a wrapped distance, which is required near the angle cut in Eq. 11.

A narrower statement follows directly. The emitted azimuths lie on the twelve directions kπ/6. Coasting preserves them, and each axis-aligned wall reflection acts by φ ↦ −φ, π − φ or φ on the planar angle modulo 2π. Each preserves the twelve-ray set and its even or odd parity until the next reset. Speed preservation alone would be insufficient. This argument concerns the received velocity, not the direction of position.

In the free archive, all 179,997 velocity azimuths match the twelve-ray set to within 6 × 10⁻¹⁴ degrees. The odd resets contribute all 385 × 3 = 1,155 failures under the paper’s six-ray test. This accounts for 1 − 1,155/179,997 = 0.993583 alignment and a mean deviation of 30° × 1,155/179,997 ≈ 0.1925°. All free non-event steps come after the last even reset.

## What survives under gravity

The order in the runner is reset velocity, activate gravity if due, integrate, check walls, then record the velocities. The archived direction is therefore measured after a step of the receiver. A reset sets speed to v₀ and overwrites the incoming velocity, including its vertical component. It can add or remove energy. Equal commanded speeds do not imply conservation over resets.

- Across the whole switched experiment exactly 985 of 179,997 rows pass the six-ray test (0.005472). Restricting to rows with gravity active gives 388 of 178,800 (0.002170). On active reset steps 387 of 1,113 pass (0.347709). These denominators distinguish the figures in §2.2. [Groups](groups.csv)
- The new labelled comparison calculates the shortest circular error from the assigned body angle. A separate 3D comparison uses the angle between the velocity vector and the assigned planar unit vector. The original six-ray question allows any fixed ray, independent of body. A twelve-ray check similarly ignores the body label. [All definitions counted side by side](targets.csv)
- Holding the measurements fixed and shifting the target by −30°, 0° and +30° gives 47, 659 and 46 planar hits within 10° respectively. These are descriptive comparisons of the same measurements. They do not randomize the event times or provide independent trials. [All twelve shifts](offsets.csv)

For the new orientation measurement, H₃ is the mean of exp(3iφ_b) over the three measured azimuths. At injection, 3θ_b = qπ/2 + 2πb, hence H₃ = iᵠ. For received angles choose r in {0,1,2,3} maximizing Re(H₃ conjugate(iʳ)). This uses the three headings only, ignores body order and recovers a class modulo four. A tie would leave the class ambiguous. The smallest best-to-second score gap here is about 0.000505. A small gap deserves caution. The four templates refer to the original planar axes.

| Sent q mod 4 | Read 0 | Read 1 | Read 2 | Read 3 |
| --- | ---: | ---: | ---: | ---: |
| 0 | 83 | 5 | 1 | 4 |
| 1 | 9 | 79 | 4 | 1 |
| 2 | 0 | 6 | 83 | 4 |
| 3 | 6 | 1 | 1 | 84 |

The trace gives 329/371 = 88.7% correct orientations. To test the shape more strictly, take the smallest possible worst angular error across the six one-to-one assignments of measured headings to the three target rays. Only 73/371 = 19.7% have error ≤ 10°. All 73 also pass the orientation test. On the gravity-free archive both tests pass 770/770. These are immediate planar responses to an imposed reset in one seed. No independent RSB event detector, baseline establishing causation, or sustained memory follows from these counts.

## Boundary failure and figure interpretation

The reflecting utility used by the runner applies one fold per coordinate. Reconstructing body 0’s proposed y at step 773 from the preceding positions, velocity, softened accelerations and velocity-Verlet position formula gives 3.555535416914012. The code maps it to 2 − y = −1.555535416914012, still outside. A second fold would bring this component to −0.444464583085988. This one-coordinate calculation illustrates the defect. It does not repair the subsequent trajectory or establish that the absolute time step resolves close encounters.

At every step from 773 to 59,999 bodies 0 and 2 are outside, giving 118,454 out-of-box rows. The maximum absolute coordinate reaches 43,577.04. The largest velocity increment, about 120.52, occurs for body 2 at step 773 without an event. The largest event increment is about 60.30. Figures 1–4 on pages 12–13 should be read with that qualification. In particular Figure 4 has no event labels, and the highest increments cannot be taken as evidence of a reset. The analysis script rolls over 500 body rows across three bodies in Figure 3. The observed sequence provides no repeated gaps between resets and only six non-event body rows before the first escape. A comparison of long-term confinement, chaos or recurring recovery needs another run with verified boundaries and integration resolution.

## Reproduction

From this folder in Command Prompt, using Python 3.11.15, NumPy 2.4.4 and pandas 3.0.3 on the local machine, run

```bat
conda activate torment
python -B check.py > check_log.txt
python -B figure.py
```

The scripts only write derived tables, output text and plots here. They read the stored binary64 arrays without pickle and use round-trip CSV parsing. The recomputed six-ray distances match the archived values within 10⁻¹⁰ degrees. The blend check uses absolute tolerance 10⁻¹⁵. The first escaped coordinate is checked within 10⁻¹². No historical simulation script is executed.
