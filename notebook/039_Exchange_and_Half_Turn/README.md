# 039 · What survives exchange and what keeps alternating?

[Notebook](../START_HERE.md) · [Research 032](../032_Plasticity_and_Stability/README.md) · [Research 038](../038_SRG_Operators_and_Seeds/README.md) · [Lab guide](../TriOcta_Lab/SEED_LAB.md)

**24 December 2026 · Local observational experiments.** The two questions involve different models. The March moving field lets us intervene on direct neighbor exchange. The complex phase-lock trajectory lets us remove the graph update from a matched restart. Neither experiment modifies the production kernel, the accepted reference or a saved Observatory run.

## Can we still tell the three groups apart?

**Partly.** After 300 passes of continuous direct exchange the original leading group still led in **58 of 72** placements. The entire order of the three means survived in **45 of 72**. With outside resonance blocked, those counts were 71 and 68. The average relative spread of the three means fell from 8.45% at joining to 1.61% with exchange and 7.92% in the blocked comparison. Computing these means requires knowing who belonged to each group. [Group means and ranks](../TriOcta_Lab/data/group_order.csv)

Can an observer recover the origin of a single glyph from its current resonance alone? We fitted a nearest-mean classifier on 60 glyphs and reserved the other 60 for scoring in each trial.

| Reading at pass 300 | Current group means | Means frozen at join |
| --- | ---: | ---: |
| Block outside resonance on the same graph | 55.28% | 54.77% |
| Exchange continuously | **37.96%** | **37.85%** |
| Scramble initial resonance within band and split, then exchange | 32.89% | 34.47% |
| Uniform three-way guesses | 33.33% | 33.33% |

At joining the original readout averaged 45.56%. At pass 300 the six placement averages for continuous exchange were 37.92%, 40.00%, 38.47%, 35.42%, 37.50% and 38.47%. Ten of the twelve preparation means exceeded the corresponding scrambled mean. These are **12 families with six repeated placements each**. The same agents interact and recur, so the individual predictions are dependent. The numbers describe these runs and this decoder. They do not establish a general memory capacity.

![Continuous exchange, blocked exchange and scrambled amplitudes for each preparation](../TriOcta_Lab/SeedPlacements.png)

[All placements](../TriOcta_Lab/data/placements.csv) · [Scrambled controls](../TriOcta_Lab/data/origin_control.csv) · [Placement program](../TriOcta_Lab/tests/placement_study.py) · [Scrambling program](../TriOcta_Lab/tests/origin_control.py) · [Ordering program](../TriOcta_Lab/tests/rank_study.py)

### Did the signal come from untouched glyphs?

Of 4,320 held-out glyph observations across the 72 placements, **4,308** received at least one positive outside weight. Their accuracy was 1,635/4,308, or 37.95%. The small residual survives excluding the 12 observations with no direct incoming link.

I split the recipients by the source weights in a passive averaging tracer. This is a descriptive split chosen during exploration. The cutoff of one half simply asks whether more weight remains at home than comes from the other two origins combined.

| Foreign tracer weight at pass 300 | Correct with exchange | Same glyphs, blocked |
| --- | ---: | ---: |
| Below 50%, with direct contact | 683 / 1,366 = **50.0%** | 833 / 1,366 = 61.0% |
| At least 50% | 952 / 2,942 = **32.4%** | 1,545 / 2,942 = 52.5% |

The pooled accuracy near one third in the second row gives little evidence of recoverable individual origin with this classifier once the outside tracer dominates. The groups were selected after evolution and can differ in other ways. The result cannot locate a critical threshold or rule out other kinds of memory.

![Seed 42, 73 and 104 example with reference rates at right](../TriOcta_Lab/SeedContact.png)

### How exchange was established

The original March merger had **zero direct cross-origin neighbor choices**. Simply translating the three centers together also gave zero in these twelve families. In the new intervention, each glyph keeps its resonance and frequency assignment while a seeded permutation redistributes occupied positions **within the same band**. The occupied sites, their band labels and counts are unchanged at joining. The resulting contact experiment is an extension of the original run.

Each of the 12 families uses seeds (42, 73, 104) + 100i for i = 0,…,11, aged separately for 200, 250 and 300 passes. The joined clock continues at 301. Each origin has 40 members with ten in each of four bands. The first five per origin and band in ID order calibrate the readout. The remaining five are held out from calibration and still participate in the physics. Frozen means use the same training members at join. Preparation age and seed both contribute to origin. We did not separate them.

Each pass selects five directed nearest neighbors per receiver. The original distance and frequency weights sum to one per receiver. With coefficient cᵢⱼ = 0.15 wᵢⱼ, the pre-drive update adds Σⱼ cᵢⱼ(Rⱼ − Rᵢ). The gate multiplies outside coefficients only. Unused weight stays at the receiving site. In continuous full-strength runs the update uses every neighbor without needing origins for weighting. Per placement **107,093 to 126,518 of 180,000 directed choices** crossed origins. Every placement had a positive accumulated mean absolute net outside contribution before driving. No clipping occurred.

The blocked comparison evolves its own resonance on the active trajectory's graph with the same drive, using only internal contributions. It isolates direct amplitude transfer conditional on the realized positions. Band centers and the common clock can still convey shared structure. The scrambled comparison permutes amplitudes at join within each band and calibration or test split. It then evolves freely from the same starting positions and noise schedule. [Research 038](../038_SRG_Operators_and_Seeds/README.md) also includes separate arrays sharing a clock with no spatial interaction.

The tracer begins as a three-component origin indicator on each glyph and follows just the weighted averaging updates on the realized graph. Foreign weight is one minus the weight assigned to that glyph's original group. It is a diagnostic of mixing, not a measured fraction of the driven resonance.

### When direct exchange ends

For shuffle seed 38 and the same 12 families, the fixed endpoint is pass 300. Current means are learned from calibration glyphs only.

| Open passes | At closure or join | Pass 300 | Matched blocked at 300 |
| ---: | ---: | ---: | ---: |
| 0 | 45.56% | 51.81% | 51.81% |
| 1 | 46.67% | 53.06% | 51.94% |
| 5 | 47.08% | 48.89% | 53.47% |
| 30 | 40.83% | 40.28% | 52.36% |
| 150 | 39.17% | 38.75% | 52.08% |
| 300 | 37.92% | 37.92% | 52.64% |

After the 30-pass exposure, another 270 passes with the gate closed left accuracy close to its value at closure. The one-pass case illustrates why a monotone decay law would be premature. Each blocked column uses its matching active graph, which can differ across durations. [Gate sweep](../TriOcta_Lab/data/exchange.csv) · [Reproduction](../TriOcta_Lab/tests/exchange_study.py)

## The half-turn

The graph decomposition was already present in [Research 032](../032_Plasticity_and_Stability/checks.md). [Research 038](../038_SRG_Operators_and_Seeds/checks.md) connects it to the three-site restriction of the January lattice. The new tests compare the actual trajectories with predictions from each recorded input and with branches that run forward independently for 100 updates.

Let u = (1,1,1)/√3, P = uuᵀ and D = 3P − 3I. Then

$$
I + gD = P + (1-3g)(I-P).
$$

At g = 2/3 this is 2P − I, a proper half-turn about u on a real triple. At g = 0.6668 the transverse factor is −1.0004. The isolated step reverses the transverse component and increases its length by 0.04%. For a complex triple the real matrix acts separately on the real and imaginary triples.

Looking along u, the axial vertices of the two centrally inverted tetrahedra project onto the center. The other three vertices of each project into opposing triangles. The half-turn maps one projected triangle to the other. It preserves axial coordinates, whereas central inversion reverses them. The agreement is exact **in projection** after identifying channel coordinates with the three spatial axes. It does not establish a physical rotation of a shell or a native interaction between tetrahedra.

![Seed 24 at the final recorded update](../TriOcta_Lab/SeedAxis.png)

### Why intensity can alternate

Write Ωⱼ = m + dⱼ, where m is the common complex mean and Σdⱼ = 0. At the exact isolated half-turn, Ω′ⱼ = m − dⱼ and the total power is unchanged. The normalized share Iⱼ = |Ωⱼ|² / ‖Ω‖² therefore obeys

$$
I'_j-I_j = -4\,\mathrm{Re}(\overline{m}\,d_j) / \|\Omega\|^2.
$$

The alternating signal comes from the cross term. A purely transverse state has m = 0 and can reverse with every intensity unchanged. A readout that separates the common and transverse modes can also miss the exchange visible in the original channels. This explains why the choice of observable matters.

### Removing the graph

The [400-seed SIMS replay](../TriOcta_Lab/data/axis_study.csv) uses g = 0.6668, ε = 0.0002, λ = 0.001, Δt = 0.02776 and samples 0–1999. At sample 1899 each branch receives a copy of the same complex triad. Each subsequent update uses that branch's own evolving state. The original branch reproduces the recorded 100 steps. The [earlier table](../032_Plasticity_and_Stability/matched_replay_06668.csv) agrees on all 400 one-step medians.

Of the 400, 121 finished below velocity 0.8. Five of those never reached 0.8. The last hit in the rest was no later than sample 1270. Thus all 100 final updates in this subset lie below the threshold. The remaining 279 had a hit at 1999.

For every seed, take the median of ½Σⱼ|Iⱼ(t+1) − Iⱼ(t)| across the 100 transitions. Then take the median across those 121 seeds.

| Branch | Median share change |
| --- | ---: |
| Full historical update | **80.113%** |
| Full at g = 2/3 | 79.388% |
| Isolated exact half-turn | 78.921% |
| Remove phase kick | 80.113% |
| Remove onsite term | 79.777% |
| Remove graph coupling | **0.0455%** |

In every one of these 121 runs the full median exceeded 15.5% and the graph-off median was below 0.061%. The full **two-step** median was 0.0256%, consistent with a strong alternating component. Among the other 279 seeds the median one-step change was 8.54%. The effect varies with the state.

In the separate prediction check, the isolated graph at g = 0.6668 acts on each actual input once. The median discrepancy from the next measured share vector was 0.0334% in the 121-run subset. The phase kick preserves instantaneous magnitudes and can still alter future interference.

Seed 24 last reached the threshold at 1006. On 1998 → 1999 its A share went from 89.2977% to 0.0632%. The isolated graph predicted 0.0630%. The exact half-turn predicted 0.0626%. [Source measurements](../032_Plasticity_and_Stability/seed24_probe.csv) · [Restart display](../TriOcta_Lab/SeedRestart.png) · [Sweep program](../TriOcta_Lab/tests/axis_study.py)

The experiment supports graph reversal as the main immediate mechanism of the observed late alternation in this window. It leaves open how the full dynamics prepared these states, why the velocity window closes and how long the pattern will persist. The moving-group experiment and the channel experiment share a measurement question. Agreement of their underlying equations has not been established.
