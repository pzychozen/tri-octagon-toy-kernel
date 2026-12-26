# Can the clock recognize its own return?

**The current state can often recognize a compatible past configuration.** It cannot determine the source of a copied configuration. The most useful additional observation in this trial was whether the flight took an odd or even number of native updates. A common phase reference carries still more information, with a different failure mode.

[Comparator](../TriOcta_Lab/web/return-identity.js) · [Test](../TriOcta_Lab/tests/return-identity.mjs) · [Preparation](identity-samples.py) · [All controls](identity-results.csv) · [Seed 24](identity-seed24.csv)

## What travels

The observer sends the three **labelled** complex channel values divided by their joint norm. They travel unchanged, with no source, seed, launch index or answer in the payload. This is a six-real transmission with one normalization constraint. It assumes the channel order is preserved even if the transport path bends. The receiving rule can read its current normalized triad x and an incoming normalized triad y. It gets no history. Missing or nonfinite channels and the all-zero state fail closed. The observer marks those decisions invalid.

* **Relative** accepts if |⟨x,y⟩|² ≥ 0.99. Equivalently, at most 1% of the incoming squared norm lies outside the complex line through the current triad. This score is unchanged by a common phase shift of the transmitted channels.
* **Parity** also knows one bit of flight timing. On odd numbers of native updates it first replaces each yⱼ with twice the complex channel mean minus yⱼ. It applies the relative rule at 0.995. This half-turn is exact for the isolated graph at g = 2/3. Here the trajectory includes the onsite term at g = 0.6625, so the correction is approximate. Flight parity refers to differences in recorded sample indices. It has no direct relationship to display frames or the signs of the magnetic poles.
* **Bearing** accepts if max(0, Re⟨x,y⟩)² ≥ 0.30. It uses the orientation of the complex coordinates as an additional shared reference. A different reference at the receiving end can make this rule fail.

These are proposed observations. Nothing is written back into the kernel. The experiment assumes receipt of an intact payload. The probability of meeting a gate, the availability of a spring and conservation of a transport budget require separate checks.

## Matched trials

For each receiver and departure, score its own return and a different seed's return at the same launch and arrival ticks, with the same model parameters. Pool 5, 15 and 30 native steps, using 48 held-out pairs. Each column of acceptances has 27,648 trials. An ideal selector accepts every own packet and rejects every other packet.

| Rule | Own accepted | Other accepted | Balanced accuracy | Approx. 95% margin |
|---|---:|---:|---:|---:|
| Relative | 12,474 | 10,930 | 52.79% | ±1.63 pp |
| Parity | 25,096 | 12,150 | 73.41% | ±3.30 pp |
| Bearing | 25,094 | 5,380 | 85.65% | ±4.74 pp |

Balanced accuracy averages the own acceptance fraction and other rejection fraction. The margins are 1.96 times the standard error across independent **pairs of seeds**, keeping the full correlated launch sequence together. These are exploratory summaries at fixed parameters and thresholds.

### What breaks

* **The phase reference matters.** Rotate each other-seed packet so that its collective phase matches the original launch. Bearing now accepts 25,972 other packets, more than the 25,094 own packets. Relative and parity scores ignore that rotation. This is a deliberately informed challenge, requiring the grader to know the departure bearing.
* **One tick matters.** A one-tick error in flight parity drops own acceptances from 25,096 to 4,804. At the same ages, cycling the three channel labels gives 5,372 accepted packets under parity.
* **An old packet can look right.** Substituting a packet from 12 ticks before the intended launch gives 22,497 parity acceptances. The arrival clock still supplies the original delay. An exact copy always receives exactly the same decision as the original. An independent origin cannot be distinguished if all available observations agree.
* **A long flight need not preserve identity.** The corrected rule gives 77.82%, 74.01%, 68.41% balanced accuracy at delays 5, 15, 30 separately. At 4,096 updates, only the first two launch windows fit. There it scores 50.63% ±1.30 pp and rejects most returns of both kinds. For seed 24 alone it rejects all 128 genuine packets at that delay. This is a different question from retention of an explicitly written counter value.
* **Self-similarity depends on the stage.** With parity, the earliest window gives 64.25%, the middle window 87.23%, and the latest 68.75%. In the latest window all 9,216 own packets return a match, but so do 5,760 other-seed packets. A stable match can be common to several preparations.

## Reproduce

From the Lab directory, use a Conda-enabled Command Prompt and Node 24.

~~~cmd
conda activate torment
node tests/return-identity.mjs
~~~

The test invokes the existing Python trajectory writer in memory, with bytecode output disabled, and compares both CSVs. Add `--write` only to regenerate them. The source is the [saved seed 24 run](../TriOcta_Lab/runs/20261224-221506-46baac/result.json), using g = 0.6625, ε = 0.003, λ = 0, no injected noise and 5,000 recorded pre-step states. The test checks that the replay reproduces the normalized payload on every sampled tick to 10⁻¹⁰. The seed 24 illustration uses seed 2101 as the other source. It is outside the held-out aggregate.

The calibration set pairs consecutive seeds 1100–1131, even as receiver and odd as other. For each rule the test picks the threshold with the largest pooled difference in acceptance counts across delays 5, 15, 30, with ties going to the higher threshold. The exploratory grid was expanded at the low end during calibration, before evaluating the test set. Thresholds then stay fixed across all delays, controls and held-out pairs 2100–2195.

Each window contains 64 launches, at 12 + 4j, 512 + 5j or 3200 + 5j for j from 0 to 63. A launch is eligible when the arrival index is below 5,000. The results table includes 13 delays and a separate pooled row. The columns cyclic, aligned, stale, rotated, copy and slip count acceptances under the respective interventions. Rotated means all channels multiplied by −1. Slip tests the own packet with one extra reported tick. Only parity uses that register.
