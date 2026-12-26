# Sharing the clock reference without erasing earlier work

[Summary by condition](summary.csv) · [Paired measurements](audit.csv) · [Storage and guard calculations](study.mjs) · [Replay](run.mjs)

**A shared reference worked in all 192 clean preparations.** It saved one triad. Sharing also created a failure mode. In one stress test the stored rhythm survived to 2.24 × 10⁻¹⁴, yet the seven older triads lost at least one protected sign in 43 cases and failed a strict undo audit in all 192.

## Which faces need to move together?

The earlier [NGI 11 guard](../../NGI_11_20261226/guard/README.md) has two outer faces, two inner faces, two adviser scores and one inspector angle. In the shared arrangement the second outer face serves as B. The receiver writes two new faces relative to it. This makes two groups of relative measurements.

* The five outer faces are B, its other outer face, the inspector and the two timing stores.
* The four inner faces are an inner reference, its other inner face and the two adviser scores.

Turning a face through δ adds that angle to its bearing. A reading θᵢ − θⱼ changes by δᵢ − δⱼ modulo one turn. All specified relative readings are therefore preserved exactly when the turn is constant within each connected group of measured faces. The two groups can have different common rotations. This statement assumes defined directions and the clamped-accumulator, zero-gain dynamics used here. Preserving only a sign allows more freedom than preserving its entire bearing.

I applied one random ±0.005 radian turn after each of 4,096 free updates, on the same tape for all four shared-reference controls. Every selected face got the same perturbation that tick.

| Faces receiving that rotation | Correct secondary | All four edited signs | All ±5° checks | Full undo audit |
|---|---:|---:|---:|---:|
| B and both new stores | 192 | 149 | 127 | 0 |
| Also the other outer face | 192 | 192 | 192 | 0 |
| Also the inspector, five outer faces in all | 192 | 192 | 192 | **192** |
| All nine faces | 192 | 192 | 192 | 192 |

Each row has 192 preparations. The four-face control isolates the failure. The guard and primary gains recovered, while the inspector moved by as much as 0.79 rad relative to B. Including that fifth face restored the inspector without rotating the four inner faces. This control prescribes coherent rotations. It does not provide a physical synchronization mechanism.

## Removing the teacher

The experiment pairs the [192 learned teachers](../teachers.csv) with 192 distinct valid cases spaced through the [NGI 08 clean bank](../../NGI_08_20261225/evidence/fresh/clean.csv). Rebuild the four signs from the original lessons, perform the prescribed guarded edit with the NGI 08 forward, echo and grant exchange, then settle 4,096 updates. Initialize the two score registers to (0.375, 0) and (−0.25, 2) with the NGI 10 encoding. The inspector starts at 27° or 32°. These are controlled register fixtures.

The teacher's physical timing coefficients drive one 360-tick turn at b = 0.885. For each midpoint, invert the time map and evaluate the actual 37-site rule for O3, O10 and O0 against I1. A single spring conducts when any of them is eligible. The listener only receives B’s own h, v, next velocity and next z. It segments three runs using the local spring residual above 10⁻⁸. The receiver uses the fixed angular-window inverse from the [handoff](../NGI_13.md). It needs a registered starting gap, direction and period. The three observed counts equaled the parent study's counts in every run. The stored vector is clipped to radius 0.75.

Write two rotated copies of B using the offsets from the handoff. Read each relative angle with the existing three-panel power measurement. With the teacher now absent, the hold function advances only the local faces with [Research 042 free updates](../../../notebook/TriOcta_Lab/web/portal-gate-math.js) and the specified perturbations. Each accumulator stays zero. The teacher vector, stored numerical estimate, route weights and old answers are unavailable during the hold and decoding. The grader uses them after readout.

| Arrangement | Retained triads | Intact after write | Intact at 4,096 | Full undo audit |
|---|---:|---:|---:|---:|
| Private B plus two new stores | 10 | 192 | 192 | 192 |
| Existing B plus two new stores | 9 | 192 | 192 | 192 |
| Overwrite one outer and one inner face | 7 | 0 | 0 | 0 |

The private mean copy error at the write was 0.007046 in the timing vector. Subsequent clean drift never exceeded 2.81 × 10⁻¹⁵. Weighted open time averaged 18.0404% at both readouts. Sharing B disturbed its shell coordinates (h, v) relative to a free reference by at most 0.002591 during teaching, 0.000954 at cutoff and 1.12 × 10⁻¹⁶ after the hold. The signs, width and relative bearings have a different sensitivity. This shared B should not simultaneously be assumed idle for another spring transaction.

The overwrite control keeps B and rotates the first outer and first inner face to encode the new rhythm. It recovered the timing vector accurately. Only 31 of 192 cases kept all four old signs. Every old interval word changed. This excludes that specific way of reusing two occupied faces.

## Independent noise during storage

Rotate the entire oscillator triad in each timing cell by a fresh independent fair ±σ after each step. With private B, the old seven faces remain outside this disturbance. All 192 guards and undos passed in every row.

| σ in radians per update | Measured RMS vector drift | Predicted RMS | Correct secondary | Weighted open time |
|---|---:|---:|---:|---:|
| 0 | < 10⁻¹⁵ | 0 | 192 | 18.040% |
| 0.001 | 0.06027 | 0.05779 | 192 | 18.018% |
| 0.005 | 0.29235 | 0.28200 | 190 | 17.589% |
| 0.020 | 0.83310 | 0.81135 | 112 | 14.541% |

The secondary score asks which of the two nonfavorite routes gets longer, using the true favorite only for grading. It does not require the longest window itself to match the favorite. At σ = 0.001 the set of longest openings changed in 16 runs, while the two secondary windows kept their ordering. A 10⁻⁹ tolerance treats equal durations as tied.

With a shared reference at σ = 0.001, 184 sign sets and 172 margin checks survived. Only one case passed the full precision audit. The private protection result depends on isolating noisy timing storage from the old registers.

The noise prediction follows directly from relative rotations. Let R = 0.75, let w be the actual vector immediately after writing, and let q = cos(σ)^(2t). Every pairwise difference of independent accumulated rotations has mean complex phasor q. Thus the expected stored vector is q w. The expected squared norm is R²/2 + q (‖w‖² − R²/2), since the relative angle between the two timing faces has the same factor q. Expanding the squared difference gives

    E ‖w(t) − w‖² = (R²/2 + ‖w‖²)(1 − q).

The table averages this prediction over the initial writes and takes a square root. It describes this explicit angular disturbance model. No measurement noise or uncertain pulse registration enters this particular test.

## Audit and cost

* The 12 conditions reuse 192 histories. The 2,304 rows do not constitute 2,304 independent teachers. In the audit, pre is after teaching and before writing, write is the immediate read, hold is after 4,096 free updates, and undo is the attempted restoration.
* The fields signs, left and right carry four correctness bits prefixed by s in the original cue order at 0°, −5° and +5°. Each deg field gives the cue’s absolute angular distance from the decision boundary. The clean minimum edited margin was 5.01084°. The strict hold audit requires all signs, their ±5° checks, equal width word and less than 10⁻⁹ error in both guard phases, recovered interval edges, all four edited gains and all three previous auxiliary angles.
* Undo uses the prior radio and proposal code after the final timing read. A grant and the original four signs, two primary gains, aperture information and auxiliary angles are required. The earlier protocol does not require a 5° margin after undo. Declined proposals do not count as successful undo. No perturbations are added during undo.
* Teaching occupies 360 ticks with one additional external teacher. Private B is prepared by 500 initial steps plus 3,000 free steps, as is the teacher. Shared B reuses the existing outer reference. Two local writes, two registered angle reads per replay and temporary pulse counts are explicit operations. The 4,096-tick hold costs 40,960 free cell updates for private B and 36,864 for shared B. A successful audit adds 325 radio ticks and 4,096 free ticks beyond the measured service. Old fixture setup, audit copies and scorer access are test overhead. No energetic cost for rotations, cloning or sensing is modeled.

Run from this directory in a Conda-enabled Command Prompt, with the sibling studies and teacher table present.

~~~cmd
conda activate torment
node run.mjs
~~~

Default replay verifies both CSV files byte for byte. Setting GUARD13_WRITE=1 regenerates them locally. No previous study, accepted reference or kernel file is written.

