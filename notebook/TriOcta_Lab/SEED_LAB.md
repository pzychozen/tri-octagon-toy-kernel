# SRG instruments

[Lab guide](README.md) · [Research 039](../039_Exchange_and_Half_Turn/README.md) · [Checks](VALIDATION.md#srg-instruments)

Open **Observations → SRG instruments**. The four workspaces use the existing lab server. Each one has a display selector above the diagram, a metric selector above the timeline, a step box, playback and a Methods sheet. After editing numerical inputs, press the large run button. The timeline and exports refer to the last calculation. A reference study stays fixed when you adjust the controls.

The trace CSV contains every measured step. The second download follows the selected display. The settings JSON records the inputs, sample, panel and metric. These observations do not write to the run library. Only the live Fingerprint option reads your selected Observatory trajectory. The other views use their own named inputs.

## Fingerprint

[Open locally](http://127.0.0.1:49739/#fingerprint) · [Preview](SeedFingerprint.png)

Start with **January · gravity**. Compare steps 402 and 770, then advance twice. Resetting stops at 770. The final two samples are graded against that last target. Both January replays stop at 772, before the historical boundary failure. The shape error is the smallest worst angular mismatch across the six assignments of three directions to three targets.

For angles θⱼ the probe reads the mean of sin(θⱼ + α) + 0.37 cos(3θⱼ + 3α). Average the readings at α, α + 120° and α + 240° to remove the first harmonic. At α = 0° and −30°, dividing the two averages by 0.37 recovers the real and imaginary parts of H₃ = mean(exp(3iθⱼ)). Compare the result with direct evaluation in **Recovery error**. The four classes use the nearest cardinal direction in the H₃ plane. Ties to within 10⁻¹² are unresolved. A large |H₃| can also occur for coincident angles, so keep the shape test alongside it.

**Observatory · Ω** follows the saved valid prefix until the first undefined phase. **TGMO** reads the two helicity rows separately from the November SRG replay. Transfer 1 has undefined input headings. Transfers 2–36 compare the incoming and outgoing phases. At β = 0.244π the factor exp(∓6iβ) gives wrapped rotations of +96.48° and −96.48° for the positive and negative rows. The second download contains all 361 rotation readings at the selected sample.

## Seed memory

[Open locally](http://127.0.0.1:49739/#memory) · [Sites](SeedMemory.png) · [Contact](SeedContact.png) · [Gate sweep](SeedPanel3.png) · [Placements](SeedPlacements.png)

1. Press **Original merger**. Check cross links, net transfer and the centered means. Correlated motion can occur with zero direct neighbor exchange. **Group order** ranks the three known populations by mean resonance at join, at the cursor and in the blocked comparison.
2. Choose **Continuous exchange**. This shuffles occupied sites within each band. Follow **Exchange weights** from sender columns to receiver rows. Each entry is the mean outside weight per receiver including the factor 0.15. The palette is scaled to 0.10. Exact displayed values are percentages.
3. Compare **Held-out predictions** and **Origin by contact**. Each origin contributes 20 calibration glyphs and 20 held out. The classifier uses resonance alone. Current means are recalculated using calibration members at each pass. Frozen means use the same members at join. The blocked experiment follows the active positions and drive but retains external weight at the receiver.
4. Try **30 passes of exchange**, then move to pass 300. The gate controls direct resonance flow through the five neighbors. Shared band centers still affect position. **No direct exchange** runs with a closed gate throughout.
5. Use **Study · 12 preparations** for six gate durations under shuffle 38, **Study · six placements** for the repeated continuous experiment and **March · drive timing** for the historical two-parent study. These views export the corresponding reference tables.

Colors in the site projection show the proportions of origins among nearby screen points. The picture rescales each pass. Projected proximity does not define the 3D graph. In the glyph CSV, incoming_links counts active directed neighbor choices, sum_outside_weight accumulates their coefficients and foreign_fraction follows a passive mixing tracer. The tracer ignores the nonlinear drive and compression. The 50% split in the contact display is exploratory. The full [protocol and limitations](../039_Exchange_and_Half_Turn/README.md) distinguish group contrast from individual recovery.

## Operators

[Open grid](http://127.0.0.1:49739/#grid) · [Grid preview](SeedGrid.png) · [Open Half-turn](http://127.0.0.1:49739/#axis) · [Projection](SeedAxis.png) · [Restarts](SeedRestart.png)

The January 2D periodic grid starts both modes from the same field. Its input to compression is the sum of the incoming field, scaled lattice difference and a per-step tanh injection, multiplied by the scheduled gain. Paper RPCO exponentiates a clipped signed logarithm. Signed RPCO restores the sign after exponentiation. Try **Three-site stencil** to see how zero and negative values separate these two conventions. The diffusion index describes the linear part alone. The probe constant affects the reading only.

To keep transfers small the grid retains selected images. The caption names the latest stored snapshot at or before the selected step. Statistics and the trace CSV include every step. **First preclip & sign** shows the common first input. The snapshot CSV includes that input and both stored fields.

**Half-turn** starts at seed 24, sample 1999. Toggle the real and imaginary projections. The triangles mark the dual tetrahedral reference along the balanced axis. Orange shows the input, mint the actual output and the white ring the exact reversal of the transverse projection. Try **Last velocity ≥ 0.8**, then step forward. Changing the comparator g leaves the recorded run at 0.6668.

The timeline compares one update at a time from recorded inputs. **100-step restarts** starts all seven branches from the same single recorded state. The restart export includes all 101 states per branch, normalized channel shares, median one- and two-step changes, and final distance to the historical endpoint. See [the derivation and 400-seed table](../039_Exchange_and_Half_Turn/README.md#the-half-turn).

## Golden tower

[Open locally](http://127.0.0.1:49739/#tower) · [Preview](SeedTower.png)

The March Tower II replay follows 80 moving glyphs through 600 passes. Select L, mean |R| or an individual band. Dashed markers show the assigned drive frequencies folded into 0–0.5 cycles per pass. The measured Fourier amplitudes use the selected terminal window after mean or linear trend removal. Vertical line heights use square roots of relative amplitude. The CSV retains linear amplitudes. The largest bin can reflect drift, window choice or imposed drive.

Compare **Disable sine drive**, **Hold L fixed** and **Test a lower bound**. Reset between comparisons to change one parameter at a time. The bound reads incoming mean |R|. **Changed vs fixed** compares two compressions of the same input for that pass. **Above 0.01** counts assigned bands whose mean absolute resonance exceeds the threshold. The band labels are assigned at initialization.

## Reproduction

Use Command Prompt in this folder. The numerical checks use preserved inputs in the neighboring notebooks. Rebuilding the study CSV files is optional and replaces the generated reference tables.

```bat
conda activate torment
python -B tests/seed_checks.py
```

To regenerate the local data, run these in order in the same environment.

```bat
python -B tests/build_seed_inputs.py
python -B tests/exchange_study.py
python -B tests/placement_study.py
python -B tests/origin_control.py
python -B tests/rank_study.py
python -B tests/axis_study.py
python -B tests/seed_checks.py
```

The two timing references are copies of [merger.csv](../038_SRG_Operators_and_Seeds/merger.csv) and [separate.csv](../038_SRG_Operators_and_Seeds/separate.csv). Reload the page to reread reference tables. Restart the lab if replacing the cached starting arrays.
