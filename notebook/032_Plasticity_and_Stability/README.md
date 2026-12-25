# 032 · When the velocity window closes, what still moves?

[Notebook](../START_HERE.md) · [SIMS paper](new_stability_class-1.pdf) · [Methods, controls and exact lab settings](checks.md) · [Seed 24 example](seed24_velocity_and_faces.png) · [All zoom outcomes](zoom_outcomes.png)

**A strong movement can disappear from one reading while remaining visible in another.** The historical plasticity sweep measures the last strong step in a composite velocity. The phase structure, channel intensities and optical powers let us ask what the trajectory is still doing afterward.

## Seed 24 connects the velocity and color work

At g = 0.6668 and ε = 0.0002 the [replay](seed24_probe.csv) crosses the center-power midpoint at sample 1,006. Its velocity is 1.38954 there, then 0.66767 at sample 1,007. That is the final transition above 0.8, at t = 27.92656. The Z-radius record stays finite to sample 1,999.

![Seed 24 at the velocity crossing and the final 14 samples](seed24_velocity_and_faces.png)

| Reading | Sample 1,998 | Sample 1,999 |
| --- | ---: | ---: |
| Recursive velocity | 0.50157 | 0.50155 |
| Third-harmonic coherence | 0.99406 | 0.98416 |
| Water polarity from the three unit phases | +1 | −1 |
| Channel 1 share of total intensity | 89.30% | 0.06% |
| Center power | 65.66% | 65.63% |
| Face A at x = 1 | 17.07% | 17.08% |
| Either face at x = 1.5 | 7.94% | 67.46% |

These are normalized model powers at 550 nm and y = 0 with the actual channel amplitudes. The water rule is an observer on the saved phases. Neither water ring was used to evolve Ω. The polarity flips on every one of the 99 adjacent pairs in the final 100 samples, without a neutral sample. A second example, [seed 62](seed62_probe.csv), never reaches 0.8. Its final phases agree, yet channel 2 changes from about 70% to 6% of the intensity. Both examples illustrate how much the choice of measurement matters.

### Why the midpoint matters

The [earlier common and transverse decomposition](../../../wt-swct-pub01/research/mathematical_atlas/entry_01_complex_triad/TRIOCTAGON_ATLAS_01_CLOSEOUT_v0.1.md) says that the isolated graph step retains the common amplitude and multiplies the remainder by 1−3g. At g = 2/3 the remainder reverses. The three powers at the lab's Fourier marker see the same magnitudes before and after that reversal. The original channels mix both parts, so their intensities can change substantially.

If C is the center power, the graph-only overlap divided by input intensity is 1−3g(1−C). At g = 2/3 this becomes 2C−1. The velocity uses the argument of the actual overlap. For seed 24, the phase increment falls from 1.27686 to 0.38134 radians across the last hit, while the Z step changes only from 0.22458 to 0.22441. The [derivation and limits](checks.md) keep the nonlinear and phase steps distinct from this graph-only calculation.

At x = 1.5 the sign pattern is (+, −, −) for both faces. Their difference vanishes, while the intensity on either face can oscillate strongly. The new observation is that the detector position already used as a zero-contrast control in [029](../029_Dual_Tetra_Color/README.md) can serve as a second measurement of the alternating channel shares.

## How far the connection held

I first replayed all 400 seeds at g = 0.6668 and ε = 0.0002. The 121 histories below 0.8 at the last sample all had a median one-step change above 0.155 in the normalized channel distribution over the final 100 transitions. Their median two-step change was below 0.000431 in every case. Eighty-five of the 121 maintained |S| above 0.9 throughout the last 100 samples. The observations support continuing alternation over that interval. A proof of convergence to a two-cycle would require a separate argument.

I then checked the other 1,246 zoom histories with complete radius coverage. For each of the **1,646 fully finite zoom records**, the lab replay reproduced the two last-hit times, both counts, finite radius count and late velocity median within the tolerances below. Repeated seed IDs across settings are paired initializations.

| Final center power | Final velocity ≥ 0.8 | Final velocity < 0.8 |
| --- | ---: | ---: |
| Below 0.5 | 1,381 | 0 |
| At least 0.5 | 1 | 264 |

The exception is [seed 308](seed308_exception.csv), g = 0.6670, ε = 0.0005. Its last phase increment is only 0.00210 rad. Its Z step of 0.66073 together with the corridor term already gives 0.82859. This is a reason to preserve all components in a future view. The table compares final samples. It cannot predict individual transition times. Even in the first 400 runs only 45 of 116 positive early last hits were within one sample of the first center crossing.

At 550 nm the median absolute step in face A power across the final 100 transitions was larger at x = 1.5 than at x = 1 for **1,642 of 1,646** histories. The four opposite cases were seeds 255 and 386 at g = 0.6670, and 91 and 96 at g = 0.6671, all with ε = 0.0005. No claim here covers broadband perception, the incomplete histories, or different horizons.

[Detailed 400-seed measurements](matched_replay_06668.csv) · [First cell](center_and_activity_06668.csv) · [Two nearby settings](neighboring_cells.csv) · [Remaining finite records](remaining_finite_cells.csv) · [Grouped checks](endpoint_checks.csv)

In the grouped table, different counts exceptions to the midpoint comparison and more_visible counts the larger x = 1.5 step. Early includes never-active records. The six replay quantities were checked against the CSVs with absolute tolerance 10⁻¹⁰ and relative tolerance 10⁻⁹. They establish agreement of those summaries. The archived tables contain no full phase histories for independent pointwise comparison.

## What the SIMS plots can tell us

The [January 10 paper, §§2.2–2.9](new_stability_class-1.pdf#page=4) brings together the last active transition from the [v3.8 study](../022_Metastable_Plasticity_v3_8/) and the ensemble survival question from [Patch 3.9.4](../025_Patch_3_9_4/). Its most useful distinction is between **where a boundary lies and how long each realization lasts**.

![The 16 zoom settings split into four outcomes](zoom_outcomes.png)

The supplied zoom tables have 6,400 rows. In all 4,754 with incomplete Z-radius coverage, both threshold indices equal the count of finite radii minus one. The two falling curves therefore share an endpoint in these records. That correspondence cannot independently establish an earlier loss of coherence. In the remaining 1,646 records, 255 have an earlier positive last hit, 9 never hit and 1,382 are still active at the horizon.

The [resampling check](finite_grid_resampling.csv) supports a localized finite-horizon change under an explicit radius criterion. The estimated location depends on ε and the tolerated failure fraction. Extending this to the paper's coherence-loss subclass requires a defined coherence exit rule, the first numerical failure on the same run and checks at longer horizons. The seed 24 trace shows why equating low velocity with lost coherence would be risky.

## Recommended implementation after review

Extend the existing **Scans → Plasticity window** results with a SIMS view. Preserve the supplied history as a dated reference. Do not change how the kernel advances.

1. Select a coupling and see seed outcomes, both historical thresholds and the fraction reaching the horizon. Separate a recorded exit, no hit and a run ending while still active.
2. Open a seed at the last hit. Align velocity, phase increment, Z step, center power, |S| and the one-step and two-step channel changes on a shared sample axis.
3. Compare individual face powers at x = 1 and x = 1.5. Keep the signed difference and the common power visible together. Use seeds 24 and 308 as contrasting examples.
4. For new runs define a structural exit explicitly and record the first non-finite observation separately. Report the tolerance, horizon and seed resampling with each boundary estimate.

**Reproduction detail.** In the supplied scan the field marked k3_scale = 0.1 is passed as a selector argument. To match this exact scan in the current Observatory use the ui initialization, theta_scaled and **k₃ scale 1**, with λ = 0.001. [The settings check](checks.md) verified the two saved arrays for seed 24. The lab, original files and accepted package were left unchanged.
