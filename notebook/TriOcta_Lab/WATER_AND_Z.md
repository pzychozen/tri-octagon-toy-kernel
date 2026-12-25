# Water & Z

[Launch TriOcta Lab](Start%20Lab.cmd) · [Domains](Water.png) · [Neutral faces](WaterFaces.png) · [Height](Height.png) · [Angle comparison](Squared.png) · [Cycle](Cycle.png) · [Research 031](../031_Emergent_Z_and_Recursive_Water/README.md)

Open **Water & Z**. One cursor connects each selected phase triple to the two phase diagrams, the three optical powers, the height sheet and the lower trace. The two experimental water rings are independent of the shared TORMENT state. The only action that moves the Observatory cursor is **Show in Observatory**.

## Three experiments

### 1 · Look inside a white pixel

Choose **Low noise · 24** and **Historical**. In the map menu select **Neutral faces**. Amber marks face A and turquoise marks face B. Click a mark or press **Neutral ›**. The inner products depend on the order of the phases. Select **Swap channels 2 and 3** and watch A and B exchange places while the length of the phase sum and third-harmonic coherence stay fixed.

The upper map is historical. The lower map is the proposed restoring control. Both crosshairs indicate the same update and domain. Switch **Rule at cursor** to compare the two states without moving the crosshair. The map is an overview, so several samples may occupy one pixel. Neutral navigation searches the full record in update order, then in domain order, wrapping at the end.

The raw maps and left summaries always describe the saved histories. The controls on the right apply only to the probe, its surface and the exported trace. Angle rotation can change the recorded reference alignment as seen by the probe. It preserves the length of the phase sum. The two phase diagrams use the same channels in turquoise, amber and periwinkle order.

### 2 · Separate face exchange from a 60° rotation

Select **Balanced SRG · flip off**. This loads the positive row of the existing six-state experiment at completed transfer 4. At x = 1, y = 0 and 550 nm, face B has the full normalized power. Step forward to 5. Face A now has the full power. Both samples have neutral polarity and coherence one. The helicity remains positive.

Choose **Emergent Z → Angle** and click the curve. The white marker follows the angle relative to the lock. At 0° the orange curve in the mean view reads d₆. Select **Rotate all phases 60°**. The signed height changes sign while the square and optical powers stay fixed. Try **Mean square × 2** to see the sixfold projection. Drag the surface to orbit.

Each channel supplies hⱼ = sin(3(α + θⱼ − 0.244)). Signed height uses Zⱼ = 0.618(1−ρ)^0.577 hⱼ on a unit disk with its center excluded. The mean is a proposed three-channel observation. The squared view plots 2 mean(hⱼ²) on a normalized vertical scale from 0 to 2. In a single-phase view the Angle curves use that phase alone. The historic single-oscillator equation is not integrated here. The surface takes the observed phases as inputs.

The markers sit at ρ = 0.73. Changing **Directions** changes the sampling grid. The rank and error always refer to recovering the complex S from the signed mean, even when the display shows a different surface. Six directions measure one quadrature. Eight, twelve and twenty-four recover both. [The calculation](../031_Emergent_Z_and_Recursive_Water/checks.md) details the assumptions.

### 3 · Compare a saved trajectory and a change of resolution

Select **Recorded Ω · Observatory**. Use **Optical weights** to compare equal phase weights against the actual saved amplitudes. Missing or zero channels make the phase comparison undefined. Time labels use the native run's time coordinate. The shared trajectory and its stored scalar z remain unchanged.

Open **Symmetry cycle**. S0–S6 illustrate the proposed circle, vesica, partition, octagon, intermediate region, hexagon and coarse circle. At S3–S6 the blur slider applies exp(−m²σ²/2) to a demonstration contour of harmonic m, with σ converted to radians. Percentages give the surviving contrast of that contour. The angles superimposed at S3–S5 are the probe phases. The illustration does not assign a seven-stage dynamics to those phases.

## Saved water pairs

The three example pairs use seed 24. The scripts use fixed drift in [−0.1, 0.1], periodic neighbors, κ = 0.25, η₆ = η₈ = 0.20 and reference phase zero. Every historical simulation and its control draw the same initial state, drift and noise in the same order. Each table entry gives the number of recorded domain updates.

| Example | Domains × updates | Noise / coupling / bias | Neutral +μ / −μ | Sixfold +μ / −μ |
| --- | --- | --- | ---: | ---: |
| [Biased](runs/20261224-100742-76720b/summary.csv) | 100 × 1,000 | 0.08 / 0.15 / 0.05 | 24 / 29 | 1,011 / 3,700 |
| [High noise](runs/20261224-100743-fa9fb2/summary.csv) | 200 × 1,500 | 0.15 / 0.07 / 0 | 3,811 / 3,515 | 6,408 / 8,392 |
| [Low noise](runs/20261224-100821-f3fd72/summary.csv) | 200 × 2,000 | 0.04 / 0.05 / 0 | 5,252 / 6,136 | 5,187 / 44,362 |

At d₆ < 0.20 the historical update adds 0.12 sin(6θ). The proposed control subtracts the same term. At θ = nπ/3 the isolated multipliers are 1.72 and 0.28, respectively. The eightfold condition d₈ < 0.20 and d₆ > 0.20 activates first-harmonic coupling. The middle branch keeps drift, bias, neighbors and noise. The regime map classifies the displayed post-update angles, which determine the next step. Polarity is a separate measurement. Direct flips are consecutive opposite signs at a site. Via-neutral flips count reversals with intervening zeros.

The historical polarity threshold |Σ exp(iθ)| < 0.30 implies |S| > 0.901 for three unit phasors. With equal amplitudes the brighter of the two faces takes over 97.76% of the three-mode power at the specified detector. The triangles are schematic. Their intensity encodes the modeled optical power. The proof is specific to those weights and detector settings. These simulations do not validate a microscopic model of water.

## Save and inspect

**Run & save pair** accepts an integer seed from 0 to 4294967295. The same controls are in **Scans → Water domains**. Choose **Open water pair** in Run library to restore a completed record.

- **angles.npy** stores little-endian float64 radians in rule, update, domain, phase order. Rule 0 is historical and rule 1 is the restoring control. Array index 0 is the first completed update. Domain indices start at zero.
- **water.json** records conventions, settings, dimensions, RNG and summary. **summary.csv** compares the two histories. **neutral.csv** lists every neutral state with angles, coherence, detector powers and deviations.
- **Trace ↓** downloads the current domain or comparison sequence with probe settings. No new simulation is necessary.

[Verification](VALIDATION.md) · [Implementation](water.py) · [Probe and maps](web/water.js) · [Sheet and cycle](web/sheets.js)
