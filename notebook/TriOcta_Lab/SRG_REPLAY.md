# Six-state SRG replay

[Launch TriOcta Lab](Start%20Lab.cmd) · [Dual core](SRG_Replay.png) · [Color fields](SRG_Fields.png) · [Memory probe](SRG_Memory.png) · [Research notebook 030](../030_Recursive_Engines_and_Qutrip/README.md)

**SRG replay** is a separate experiment in the lab. It uses the fixed November 2025 linear transfer with the listed basis and operator order. The simulator keeps the raw complex vector through every stage. The state weights and optical readouts use a normalized copy. A replay has its own transfer count and reads no TORMENT history. Each of the two shell drawings in the Observatory still follows the same native Ω.

## Three experiments

### 1 · A return with a different orientation

Press **Reset**. The starting vector is localized in corridor 0 with positive helicity. The replay opens at transfer 3. Read **k = 0** and both helicity totals. Toggle **Helicity flip** without moving the slider.

| At transfer 3 | Flip on | Flip off |
| --- | ---: | ---: |
| Corridor 0 | 100% | 100% |
| T+ | 52.1678% | 100% |
| T− | 47.8322% | 0% |
| Symmetric core | 33.3333% | 33.3333% |
| Raw norm | 0.111507 | 0.111507 |

**Next return** moves to the next positive multiple of three. The corridor distribution recurs while the raw norm continues to shrink. The dashed line in **Helicity** shows T+ in the opposite control. Differences are in percentage points. The diagram places each opposite pair on one diameter to make the two rows of the original basis easy to see. These positions are a drawing convention. The historical 45° construction is available separately under **Observations**.

### 2 · An optical swap with the flip off

Set **Corridor start → Balanced**. Turn off **Helicity flip**. Choose **Color fields** and move through steps 3, 4 and 5. At 550 nm the full weight moves from the center to face B to face A. T+ remains at 100%. At the marker the integrated luminances at step 4 are approximately 0.00810 and 0.98382. They exchange places at step 5.

At step 4, select **Flip**, then **TGMO** inside the step. The three corridor powers remain equal. Their relative phases change, moving the light at the marker. Select **REFU** to see the final raw norm. Each stage changes the central drawing and right-hand meters. The lower chart always reports complete transfers. Moving the slider selects the final stage again.

The two sectors are orthogonal inputs to each virtual detector. The rendering sums their intensities after interference among the three channels within each sector. In the [lab optical convention](OBSERVATIONS.md), for a nonzero six-state vector with rows v₊ and v₋,

    Iσ(q,λ) = Σₕ |Σⱼ vₕⱼ exp(−i σ (550 nm / λ) q·Aⱼ)|² / (3 ‖ψ‖²).

Here σ labels a detector face, h a helicity row. At x = 1, y = 0, the 550 nm outputs are the f₂ and f₁ powers. The center measures the f₀ power, the symmetric core. Both faces use the same 5800 K illuminant and CIE 1931 2° weights as the [original observer](OBSERVATIONS.md). The chart and right-hand percentages show monochromatic powers. The color images and Y values show broadband response.

The flip and the helicity phase act by a common unitary matrix on the two rows. Summing squared amplitudes over those rows removes this transformation from the measurement. Changing the flip therefore changes sector populations while leaving this color comparison invariant. The display does not measure helicity.

### 3 · What a previous visit leaves behind

Choose **Memory**, then change **Half-life** from 3 to 1 or 10 transfers. The blue trace shows symmetric-core occupancy P. The purple trace is a proposed scalar observer of recent occupancy.

    H₀ = 0,   a = 2^(−1 / half-life)
    Hₙ = a Hₙ₋₁ + (1 − a) Pₙ,   n ≥ 1.

Only completed transfers contribute. The half-life is measured in SRG transfers. The observer is inspired by the chamber paper’s decaying memory integral. It replaces the unknown spatial input with normalized core weight, and the coefficient fixes the steady response to a constant input. No field, material dynamics or memory feedback is inferred. Changing H leaves all six amplitudes unchanged.

## State, controls and outputs

The three localized launches select one corridor. **Balanced** sets all three components equal in magnitude and phase. The ±120° starts apply the indicated phase difference between adjacent components. Each start can use either initial helicity. The run length is 3–120 transfers. The half-life accepts 0.25–120. These are interface ranges.

The six normalized component powers are arranged in basis order (0+, 1+, 2+, 0−, 1−, 2−). Select a node or choose its label to inspect the corresponding raw complex amplitude. Colored disc area represents normalized power. The spokes represent phase. For amplitudes at or below 10⁻¹³ of the norm the drawing suppresses phase and displays an approximate zero. Exported amplitudes retain the numerical values.

The operator order is RPCO → flip → TGMO → REFU. The frozen decimals are λc = 0.618, γ = 0.577, η = 0.423, Θ = 0.244. The two controls differ only in β = πΘ versus β = 0. The helicity phase α = 2πΘ stays active in both. Stage values follow the matrices checked in [030](../030_Recursive_Engines_and_Qutrip/README.md), including the same-corridor flip pairing. The historical example tables disagree at some intermediate steps.

**Save both controls** writes a new entry under **Run library**. **Scans → SRG control pair** saves the same experiment directly. **Open SRG replay** reads the saved arrays. **Reuse inputs** loads its settings in Scans. The lab includes a [24-transfer localized pair](runs/20261224-094301-16afcb/) and a [120-transfer balanced pair](runs/20261224-094423-8a1e96/).

| File | Contents |
| --- | --- |
| [summary.csv](runs/20261224-094301-16afcb/summary.csv) | One row per completed step including step zero. Both helicity totals for each control. Common corridor, Fourier, raw norm and memory columns are taken from the flip-on run. |
| [stages.csv](runs/20261224-094301-16afcb/stages.csv) | Both controls, initial state and four outputs per transfer. Raw real and imaginary components, normalized powers and readouts. Intermediate memory cells are blank. |
| [srg.json](runs/20261224-094301-16afcb/srg.json) | Full replay. Index 0 is the initial state. For n ≥ 1 the four stages occupy indices 4n−3 through 4n. The memory sequence uses the completed step index n. |
| [config.json](runs/20261224-094301-16afcb/config.json) | Reusable settings and the independent kernel label. |

[Implementation](srg_replay.py) · [Independent checks](tests/srg_checks.py) · [Validation](VALIDATION.md)
