# 038 · What can a seed remember when the rhythm is shared?

[Notebook](../START_HERE.md) · [January grid paper](originals/refu__rpco__tgmo-1.pdf) · [March glyph paper](originals/SRG_paper.pdf) · [Corrections and source map](checks.md) · [Previous experiment](../037_Event_Gated_Export/README.md)

**24 December 2026 · Local research study.** I would preserve two measurements side by side in the clock. One asks whether signals rise and fall together. The other asks whether we can still identify the groups that produced them. The supplied March collision program gives an unusually clear example of why we need both.

## 1 · The three original groups remain distinguishable

I replayed the three-group experiment from the March source. It prepares groups of 40 glyphs for 200, 250 and 300 passes and then runs them together for 300 passes. I kept the original memberships when measuring the outcome.

![Three groups before and after centering, and the effect of drive timing on ten paired mergers](merger.png)

| Original group | Mean absolute resonance at joining | Mean over final 30 passes |
| --- | ---: | ---: |
| A | 0.151074 | 0.150592 |
| B | 0.132125 | 0.131542 |
| C | 0.157204 | 0.156350 |

The population standard deviation of the three means divided by their mean is **7.27% at joining and 7.25% at the end**. Over passes 101–300 the three pairwise correlations range from 0.9897 to 0.9954. The ordering C > A > B survives. The upper plots use the same last 50 passes. Subtracting each group's own mean makes the shared timing visible and removes the level difference that distinguishes the groups.

This is evidence of retained contrast over the measured interval. The labels were available to the observer. An independent test of identity would need to recover origin from held-out data without those labels. [Group means](group_means.csv) · [All 300 passes](triple.csv)

## 2 · What did the merger actually connect?

I recorded every directed five-neighbor choice in the historical post-join replays. Across the ten timing trials, six phase-offset trials and one triple trial, **zero of 1,530,000 directed neighbor selections crossed the original group boundary**. The closest intergroup distance in the triple run was 4.096 in model coordinates.

The join still matters. The program computes one position center per frequency band across the joined array. That center can pull on distant groups, altering later positions and local neighbor weights. The groups also share a pass counter and imposed sinusoids. Putting the arrays together, sharing a center, and exchanging resonance directly with another group's neighbor are three distinct events. [Contact counts for all 3,000 passes](contacts.csv)

I repeated the six phase-offset experiments with A and B in separate arrays, each with its own graph and centers. I matched the post-join clock and the ordering of the random draws. These two fields had **no interaction with each other**.

| Mean-resonance correlation over post-join passes 101–200 | Lowest | Highest |
| --- | ---: | ---: |
| Historical joined run | 0.988810 | 0.998563 |
| Separate fields on the same clock | 0.994436 | 0.998861 |

The high correlation can occur without contact. Removing the imposed sine after preparation reduced the standard deviation of each separate group's mean by more than a factor of 1,200 in all six comparisons. At that scale even a high correlation can reflect tiny variations. [All six comparisons](separate.csv) · [Zero-offset trace](pair_trace.csv)

## 3 · Does the incoming compression bound carry a memory?

In the March collision program each pass reads the incoming resonance and sets

    Lₚ = 9 (1 + ε mean |Rₚ₋₁|).

The merger writes an average of the parents' two previous bounds. The first new pass replaces that average before compression. In each of ten timing trials I changed the inherited scalar to 123 in a copy. The next bound and all next position, velocity and resonance arrays agreed exactly with the original.

I also held L at 9 throughout preparation and all 150 post-join steps in those ten trials. The paired position, velocity and resonance arrays agreed exactly on every compared pass. No tested input crossed a fixed log bound. This result leaves open the behavior of other trajectories that reach a clipping boundary. [Compression checks](clip_checks.csv)

### A timing control changes the conclusion

The March timing experiment uses the same two seed IDs, 42 and 137, ten times. It advances A by 0, 5, …, 45 extra passes. Each delay changes the incoming state and the phase of the imposed drive because the joined clock starts at the older parent's age. In the lower plots, ΔL is the signed parent difference. The outcome is the mean absolute resonance over the last 30 of 150 post-join passes.

| Comparison | Pearson r with ΔL |
| --- | ---: |
| Incoming mean absolute resonance | +0.8605 |
| Historical final outcome, reproduced | −0.8568 |
| Final outcome with only the sinusoid evaluated at passes 201–350 in every trial | +0.8394 |
| Final outcome with the entire post-join clock aligned to the same passes | +0.8350 |

For each timing, the sine-only comparison holds the initial arrays, random draws, noise scale and H schedule fixed. Only the phase used in the imposed sine changes. These ten timings are dependent comparisons. The reversal shows why the historical association alone cannot identify a causal action of ΔL. The recorded ΔL still gives useful information about preparation. [Paired rows](merger.csv) · [Source and controls](collision_check.py)

## 4 · A direct connection to the three-body compass

The January app reads a field through a scalar fingerprint. Set its parameters to c = 1, w = 0.37 and m = 3. I supplied planar heading angles as the field for a new observation. For a rotation α of the *measurement*, write

    F(α) = mean[sin(θ + α) + 0.37 cos(3θ + 3α)]
    A(α) = [F(α) + F(α + 120°) + F(α + 240°)] / 3.

The three first-harmonic terms sum to zero. Tripling each rotation adds a whole turn to the cosine. Consequently

    A(α) = 0.37 Re[exp(3iα) H₃],     H₃ = mean exp(3iθ)
    H₃ = [A(0°) + i A(−30°)] / 0.37.

**Two sets of three readings recover the entire complex compass.** The projection works for arbitrary headings, including a deformed triangle. I tested the supplied fingerprint routine on all 770 free and 371 gravity reset records in notebook 037. All 1,141 classes matched. The largest complex error was 1.18 × 10⁻¹⁵. These are repeat measurements of existing records. [Measurements](compass.csv)

![Two triangles with orientation class 2 and different third harmonic amplitudes](compass.png)

At step 402 the three-way heading error was 7.93°. At step 770 it was 92.51°. Both still read class 2. A class can survive substantial deformation. Conversely, a large |H₃| alone cannot distinguish three properly separated headings from three coincident ones. Keep the one-to-one shape check.

The same angular statistic appears in the kernel. For the three nonzero prestage phases φᵢ, the kick can be written

    Δφᵢ = 3 λ Im[H₃ exp(−3iφᵢ)].

I checked this against 256 test prestages using the local kernel function. In the November six-state replay, the TGMO stage rotates H₃ within the two helicity rows by opposite factors exp(∓6iβ), since each corridor offset vanishes on tripling. These are identities on each model's own angles. No step equates a body's velocity with a kernel channel. [Matrix correspondence and limits](checks.md)

## 5 · What I would put in TriOcta Lab

1. **Three-angle fingerprint.** Add the two sets of rotated readings beside the existing compass. Show the raw fingerprint, recovered H₃, class margin and three-way shape error at a shared cursor. Also offer a view of the six-state TGMO stage with separate helicities.
2. **Operator comparison.** Keep the January grid as a separate experiment. Compare positive and signed RPCO on exactly the same input with preclip magnitude, floor and cap hits, plus the three-site grid reduction. Use distinct labels for the six-state matrices and the March glyph map.
3. **Timing and contact.** Replay the March cases with joined and separate groups, common or original drive phase, and fixed or adaptive L. Display contact counts, absolute levels, centered traces and raw amplitude before reporting correlation.
4. **Frequency and amplitude.** Mark assigned frequencies and their nearest Fourier bins on the measured spectrum. Vary the window and remove the drive as a control. Report label occupancy, amplitude above threshold and new spectral peaks separately.

I would start with the first and third. The clearest next memory experiment is to measure whether origin remains recoverable **after verified cross-group neighbor exchange**, with a matched separate-fields control. None of these proposals supplies feedback to TORMENT. This entry contains analysis, data and checks only.
