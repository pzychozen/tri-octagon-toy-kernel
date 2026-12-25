# Dual planes · Geometry, growth and seed matching

[TriOcta Lab](README.md) · [Research 041](../041_Dual_Planar_Instability/README.md) · [Seed 5 and the memory question](../041_Dual_Planar_Instability/SEED_RELATIONSHIPS.md) · [Verification](VALIDATION.md#dual-planes)

Open **Observations → Dual planes**. The first three tools read the same archive of 2,400 runs. Their lower axis is **seed ID**. Moving its cursor changes which recorded run you inspect. The scalar Saturation tool has its own time axis. None of these tools advances or writes the shared TORMENT state.

## Start with seed 24

![Two measurements of the same 100 seeds](PlanarMatching.png)

1. Open **Seed matching**. The default is 45°, α = 0.20, with the spectral peak at times 50 and 100. The white rings identify seed 24. Its energy rank changes from 6 to 87 while its peak rank stays at 23.
2. Choose **Next scale exception**. The [shared multiplier plot](PlanarScale.png) shows the absolute relative deviation from the median ratio, with a display floor at 10⁻¹⁶. Seed 5 is the sole exception at the default settings.
3. Select **Rank changes**. The colored lines show recorded movements. The top of Measurements shows the result of replacing just the selected final reading with the value implied by the median scale. Only seed 5 restores all 100 ranks. [See the three affected seeds](PlanarRanks.png).
4. Try α = 0.14 and 0.17. Switching the observable changes which distinctions survive. **Two couplings** compares a matched seed at time 100 in two different cells. The selectable “earlier” coupling is the first member of the comparison.
5. Select **Held-out matches** or **Run 1,000 splits**. For the fixed split, IDs divisible by five calibrate the scale. Each remaining query chooses its nearest candidate in log space. Ties share credit. Repeated splits use 20 randomly chosen valid pairs to calibrate and permute the remaining queries for a control. Precision affects this matching step only. [Matching panel](PlanarHeld.png)

The random splits reuse the recorded samples. The browser uses its own seeded shuffle, so the averages differ slightly from the Python notebook. Exact ranks use unrounded readings. Invalid pairs drop out. A relative range of at most 10⁻¹⁰ counts as flat and disables identification. Matching the same seed can reflect common initial conditions or simple scaling. It provides no direct test of information exchange.

## Geometry scan

![All 24 measured settings](PlanarMap.png)

Select a cell, then choose a seed from its strip or the **100 seed labels** view. Switch the event between runaway alone and amplified plus runaway. The **Threshold curves** view offers α or the proposed α cos θ. All orthogonal samples project to zero, so use the raw axis or the map to distinguish them. The side panel reports the raw 50% crossing and its sampled bracket. Missing crossings remain blank. The 90° series had no recorded runaway through α = 0.23.

## Growth

![Late gain across the three angles](PlanarGrowth.png)

**Late growth** compares E₁₀₀ with four times E₅₀. **Energy / α²** tests coupling dependence. **Initial scaling** compares the two recorded checkpoints against E₀ times the squared step count. The time assigned to E₀ needs the historical source to settle. Select **Inspect flagged seed 26** to see the negative energy at 0°, α = 0.23. The audit preserves the historical log of −30 and shows the effect on the median. Growth ratios omit the invalid energy. Historical classification remains untouched.

## Saturation

![Independent scalar example](PlanarSaturation.png)

The reference evaluates dA/dt = λA − γA³, with λ = αG − λ₀ and γ positive. Use cosine or a manual gain. In the growing example a positive initial amplitude crosses the selected threshold and tends toward √(λ/γ). Try **Neutral λ = 0** and **Orthogonal decay**. **First threshold hit** moves the cursor to the first sampled point at or above the threshold. Measurements reports the refined time. **With & without damping** compares the cubic equation with its linear term alone.

These illustrative settings have no fitted relationship to the GPU experiment. The archive lacks the solver, full field histories and spectral mode IDs. The original two-field angle is independent of the displayed shell sizes and tetrahedral orientation.

## Reproducing a comparison

Each view has **Methods**, trace CSV, a second CSV and settings JSON. For the three archive views the settings include the archive SHA-256. The second CSV provides cell thresholds, growth summaries or calibration splits. In Saturation it records the equation parameters and the first hit. The matching trace keeps observed values separate from the three hypothetical `if_scaled` columns.

Append `#matching`, `#planes`, `#growth` or `#saturation` to the running lab address for direct entry. [Math](web/planar-math.js) · [Data preparation](tests/build_planar_data.py) · [Tests](tests/planar_checks.mjs)
