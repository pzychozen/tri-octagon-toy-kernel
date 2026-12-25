# Three-body probe

[TriOcta Lab](README.md) · [January source study](../037_Event_Gated_Export/README.md) · [Equations and archive checks](../037_Event_Gated_Export/checks.md) · [Validation](VALIDATION.md#three-body-probe) · [Release results](data/retention.csv)

Open **Observations → Three-body probe**. The local lab accepts `#probe` for the compass and `#retention` for the release study. The two January recordings remain available without any Observatory run. The receiver reads the internal history in one direction. No external velocities or positions are sent to TORMENT.

## How long does the receiver retain the orientation?

Choose **Retention** on the January pair. The study takes the recorded positions and velocities just after reset 770, fixes the commanded orientation at class 2 and allows no more resets. The receiver continues with softened gravity and repeated wall reflections. The positions and speeds are carried forward from the recorded state, including any distortion already present there.

![Retention at the first missed tick, with the fine crossing and return between recorded samples](ProbeRetention.png)

**For this particular state the first orientation loss occurs about 0.0915 model-time units after release.** The source clock advances by 0.05. It therefore reads a match one tick later and a miss two ticks later. The original boundary failure comes at the third tick. An independent numerical integration of the same three bodies locates the first crossing near 0.091523876 before any wall is reached in this interval.

| Question | Answer for the fixed release |
| --- | --- |
| What is preserved at release? | The class of the planar triangle. The three-way error already exceeds 92°. |
| What does the finest in-app row show? | With 1,024 substeps per tick, the first sampled loss is at 0.091553. |
| Does it return? | That row first regains the class near 0.156299. The first return on the original sampling grid is tick +15, or 0.75. |
| What if gravity is switched off at release? | The coast control first misses at tick +33, or 1.65 sampled model-time units. It starts from the same received velocities. |
| What if the approach to 770 is recomputed? | The starting class can change with integration resolution. Some refinements arrive without an initial match. |

The initial interval ends at the first loss. A later return is reported separately. The short return near 0.1563 falls between the samples at 0.15 and 0.20. The control for gravity off inherits the accelerated velocities from the gravity run. The original free archive starts much earlier with different velocities.

**Read the graph.** White dots show original sampling times. The fine trace is the signed angular offset from the commanded orientation, reduced modulo 120° into [−60°, 60°). It breaks at the angular wrap. Gold lines at ±15° delimit the target class. Pink marks first loss and blue marks first return at the chosen substep resolution. The slider and jump buttons visit whole source ticks. **Export substeps** saves the finer curve.

**Change the question.** Select a refinement row, or choose a different reset and press **Run release study**. With **Saved release state**, every row starts with the same post-update positions and velocities. With **Gravity onset · #400**, each row begins at the archived step 399, replays the prescribed resets through the selected release and then continues without resets. This comparison is available for January resets 400–770. The coast and single-fold controls always retain the archived release state.

![Preparation sensitivity when the trajectory is recomputed from gravity onset](ProbePrepared.png)

The second experiment tests the sensitivity of the state arriving at release. In the saved Node results, six of eleven rows missed at release. A zero under these conditions means the intended class was absent at the start. The later trajectories depend on numerical resolution, particularly around close encounters. The fixed-state result describes one receiver and one orientation criterion. It does not establish a general memory duration.

## Four ways to inspect the record

### 1. Compass

![Commanded and received angles at the final event](ProbeCompass.png)

Try **All three match** at #402 and **Last reset** at #770. The class is the same. The worst planar heading error under the best one-to-one assignment grows from 7.93° to 92.51°.

The sector q commands directions 30°q + 120°b for b = 0, 1, 2. The dashed inverted triangle is the set obtained by advancing q two sectors. The triangle repeats after four sectors with cyclically permuted labels. These directions live in the receiver’s velocity plane. The dual tetrahedra provide a related projection, without assigning receiver positions to shell vertices.

The compass averages the three unit arrows after tripling their azimuths, H₃ = Σ exp(3iφ_b) / 3. At a perfect reset H₃ = iᵠ. The closest of 1, i, −1 and −i identifies a class modulo four. Margin is the difference between the two largest projections onto these four axes. A margin ≤ 10⁻¹² or undefined heading gives an unresolved reading, which interrupts retention. The separate three-way test requires three distinct target matches within 10°, allowing relabelling.

Under gravity the January archive yields 329 of 371 orientation matches and 73 of 371 three-way matches. **Body labels** shows who received which direction. The assigned planar comparison gives 659/1,113 body hits, the assigned 3D comparison gives 389/1,113, the six-ray test gives 387/1,113 and the twelve-ray test gives 799/1,113. A perfectly received odd-sector heading is 30° from the nearest fixed six-ray direction.

### 2. Gates

![Z threshold and adjacent samples at step 771](ProbeGate.png)

A stage change triggers a reset. A turn of total Z strictly above 15° also triggers one when both adjacent norms are at least 10⁻¹⁰. Missing angles stay unavailable. The four stage changes occur at steps 1, 4, 7 and 10. The turn test fires on steps 2–770. Their union gives 770 consecutive resets. At step 771 the current norm falls below the floor. At 772 the preceding norm still fails. The corridor clock continues.

**Inspect components** opens the same sample in [Settling order](ORDERING.md). The link selects the unturned J and total Z signal with historical v5 window / hold / tail sizes pinned at 30 / 7 / 60. It shows at least the first 1,200 samples if available and extends the prefix to include the cursor. **Return to probe at cursor** brings the selected index back to Gates. Receiver playback begins at step 1.

### 3. Paired replay

![Two receiver boxes with a shared cursor and camera](ProbePair.png)

Drag to orbit both cubes together. The arrows show directions at fixed display length. Trails use the recorded positions. The table and export preserve the coordinates. The red shaded region in paired charts starts with the first gravity-path failure. [Inspect the failed box](ProbeEscape.png).

The two histories share the exact same internal samples and agree externally through step 399. The historical wall check folds each crossed coordinate once. Step 773 sends a proposed coordinate of 3.5555 to −1.5555, still outside the cube. Both escaped bodies are omitted from the box picture. Samples from the first escape onward remain available for inspection and are excluded from the response counts.

### 4. Response

![A count of eligible triples at each lag after a reset](ProbeResponse.png)

Lag zero is the observation immediately after a reset, external integration and wall check. Later lags follow the same target until the next reset, first wall failure or record end. Select a bar or enter lag 0–120. A bar with no eligible observations is hatched. The denominator n counts triples. The body-level metrics have three observations per triple.

Free response includes all valid resets. The gravity comparison starts at the switch. For the archived gravity path the first four counts are 371, 1, 1 and 0. The single eligible observation at lag one matches. That fraction cannot be extrapolated to the other 370 resets. Use Retention to follow an isolated release instead.

## Fresh experiments and exports

Choose **New · January core** or **New · Observatory core**. The external initial positions are fixed to the January initialization so changing the history does not introduce a different spawn. Controls include the last step, turn threshold, norm floor, start event, G, wall rule and substeps. Edit them and press **Run receiver pair**. A gravity switch beyond the event count leaves that branch coasting. New runs are temporary. Export any results you want to keep.

The model uses unit masses, speed 0.20 on each reset, softening 0.01, and the selected source sample interval. Each gravity substep applies velocity-Verlet, followed by wall handling. Repeated reflection folds every crossed face and reverses velocity for odd crossing counts. This enforces confinement. It leaves the integration approximation during a substep, including acceleration evaluated before the wall fold, subject to time-step sensitivity.

- **Export trace** saves both world histories or the selected release branch. The paired trace includes raw coordinates and velocities, validity, both Z norms, reset cause (0 none, 1 stage, 2 turn, 3 both), target, H₃ and body-hit counts.
- **Response table** exports both worlds and all 121 lags. The first-example field is zero for empty groups.
- **Refinement table** distinguishes the fixed and recomputed starting steps, substep loss and return, whole-tick miss and return and any wall failure. Blank times indicate no recorded event within the valid horizon.
- **Export substeps** saves the selected branch’s signed offset, elapsed time and original-clock markers.

The lab reads [the packaged histories](data/probe.npz). [Numerical results](data/retention.csv) include four extra short high-resolution runs and the independent check is documented in [Validation](VALIDATION.md#three-body-probe).
