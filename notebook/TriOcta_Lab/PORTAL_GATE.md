# Portal gate and memory

Open **Observations → Cube geometry → Portal gate** or use the Portal gate shortcut under Portal geometry. The seven tools run on their own copies of the historical 042 states. The Observatory still draws one TORMENT state at two sizes. No observer writes to that state, its saved runs or its kernel.

[Original research](../042_Portal_Geometry/gated_pair/README.md) · [Two receivers](../042_Portal_Geometry/gated_pair/mirrored/README.md) · [Four faces](../042_Portal_Geometry/gated_pair/return/README.md) · [Verification](VALIDATION.md#portal-gate-and-memory)

## Panel return after 4,096 disconnected updates

[Findings, controls and reproduction](../042_Portal_Geometry/gated_pair/panels/README.md) · [Panel readings](PanelReturn.png) · [Exchange](PanelExchange.png) · [Noise](PanelNoise.png)

Open **Panel return** or launch with #gate-panels. Select 4096 and compare **Original two links** with **Panel 1 · coherent**. Three directions come from the existing folded panels. This extension sums the current outer face amplitudes with a relative phase weight before taking power. It broadcasts one bounded magnitude to the reset pair. All four accumulators stay at zero.

Select **Exchange D between signs**. The chart scores against the original label. At 4,096 a score of zero means every decision followed the exchanged angle. At 16 ticks the original sign still wins. Try a common rotation, erase D or block either direction. Under **Unchanged** on panel 1, select a noise sweep to see how quickly the clean score deteriorates. The upper readings always show the current outer pair, even when the chosen comparison ignores them.

## Try the original return

![Constant spin and the return readout](PortalGateConstantSpin.png)

1. In **Return trip** choose **Norm · synchronized** and **Constant · centered**. Select **3**. The gate samples one update at 30° and another at 90°. Between them the outer pair spends 19 ticks alone. Both original inner states are discarded. At 256 updates after return the new pair’s relative angle recovers all clean signs. Independent reset errors of just ten picoradians reduce the repeat score to 67.24%.
2. Select **0.5**. Seven updates land in each opening and 113 ticks separate them. The outer faces can still read the sign. Every inner decision is unresolved. Under **Vary closed interval**, choose **4096** for the long delay, then **16** for the short one.
3. At 16 ticks, compare **Erase outer angles**, **Fix return proximity at 1** and **Fix return ρ at 0.65**. Only the third stops clean recovery. Block either direction to check the reset. With **Constant · half-step offset** at 4°, the discrete samples miss both openings.

The two diagrams show the same two cubes separately for clarity. The outer diagram is the retained pair just before a return intervention. The inner diagram is a new pair after return and 256 more free updates. Switch signs and pair numbers to inspect an individual prediction. The lower plot uses equally spaced tested conditions. Its connecting lines are visual guides. [Long delay preview](PortalGateReturn.png).

## Read a message without a known starting bearing

In **Twin faces** switch the camera between **Along 0–7** and **Outward face frames**. Choose **Before write** to see the opposed offsets around an unknown shared bearing. Move to **Cut + 4096**. The diagram follows the selected clean pair. The lower chart always tests the last checkpoint. Rotate the view by dragging.

* The default is the clamped ±1% norm control with independent counters. The historical and instantaneous phase settings send ±0.025 rad. The spread shown in the selector belongs to the sender. The receiver bearing spans the full circle.
* With **Instant phase · ±0.001** and **All independent**, the interval rule scores 89.55% on 512 new paired starts. It resolves 810 signs correctly and abstains 214 times. **Identical forces** applies the same numerical gain and extra spring to both receivers. It reproduces the clean score. With the wider sender spread, performance is near chance.
* Change **Independent error**. The shared error curve uses the exact cancellation of equal rotations. The independent error is applied as the difference of two rotations to the current phase. The [separate repeat](../042_Portal_Geometry/gated_pair/holdout.csv) directly perturbed the starting triads. Counters, bearing, histories and reference twins are excluded from the two-face rule.

[Opposed coordinates](PortalGateFaceFrames.png) · [Late readout](PortalGateMirrors.png)

## Inspect the original pair

| Tool | What to try |
|---|---|
| [Gate replay](PortalGateReplay.png) | Positive, negative and unturned writes use the same preparation. Compare a physical gate, blocked channel, isolated gain or spring, held orientations and early or late access. The highlighted geometry shows physical crossings. Shaded updates show actual access. Origin is the common scoring point. |
| Carriers | Compare 19 transplants at the scoring origin. Choose an observable and click a row. The lower trace compares that intervention with an intact receiver. A twin is available for this diagnostic. |
| [Recovery](PortalGateRecovery.png) | A local worker prepares and tests the selected protocol. Choose measurements, noise and a counter residue to inspect. The filter affects only the raw scatter. Click a point for its clean replay. The worker knows the lag and B’s own counter residue. |
| Arrangement | Compare seven starting offsets given exactly the same input tapes. Change the free lag. The lower plot is a separate archived known-bearing experiment at 256 ticks. Its settings are labelled separately. |

The original pair's four tools share write settings. Reset restores their defaults. The two-face and return cohorts each have fixed protocols. Displayed cohort summaries come from the local studies. The selected trials are recomputed in the browser. JSON export captures the displayed experiment, settings, selected trial and relevant data. The live recovery worker draws its own repeatable measurement errors. Archived noise scores can differ because the random sequences differ.

## Reproduction

Use Command Prompt in TriOcta_Lab. The builders refresh only generated research outputs. The original preparation tables are described in [Methods](../042_Portal_Geometry/gated_pair/METHODS.md).

~~~bat
conda activate torment
python -B tests\build_portal_gate.py
node tests\mirror_study.mjs
node tests\return_study.mjs
node tests\portal_gate_holdout.mjs
node tests\portal_gate_checks.mjs
~~~

The return builder includes the constant-speed sweep. For a live mesh check append the running lab's port to the last command. The [browser harness](tests/browser.mjs) accepts a new empty Firefox profile directory, the lab port and the mode bridge.

[One-way model](web/portal-gate-math.js) · [Paired faces](web/portal-mirror.js) · [Four faces](web/portal-return.js) · [Independent repeat](tests/portal_gate_holdout.mjs) · [Archive and UI](web/portal-gate.js). Direct launch fragments are #portal-gate, #gate-carriers, #gate-recovery, #gate-orientation, #gate-mirrors and #gate-return.
