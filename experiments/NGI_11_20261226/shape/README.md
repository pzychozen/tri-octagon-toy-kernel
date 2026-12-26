# NGI 11 · Learning the boundaries of doubt

[Study totals](summary.csv) · [Paired streams](streams.csv) · [Boundary paths](paths.csv) · [Live phase test](panel.json)

**The clock can change where it checks using one observed arrival at a time.** All six boundaries started closed. In 32 of 32 street streams, the zero-surprise arc narrowed as inspections became less useful and widened again when quality returned. The other two arcs did poorly. An independent test with a deliberately asymmetric opportunity showed actual rotation of all three arcs.

The rule was designed for this study. It never receives inspector quality, either road's hidden label, the unchosen outcome, the time of a change, a pretrained gain table or a desired angle. The NGI 10 quadrant encoding, the choice of three active quadrants, the initial center in each, a check price and an exploration rule are supplied. The native update stays unchanged.

## What moves an edge?

Let n be the surprise count and x the current signed opinion. In the NGI 10 encoding the registered opinion angle is cₙ + z, where cₙ = 45° + 90°n. In degrees,

    z = (−1)^(n+1) × ½ asin(√3 x / 2).

Only n = 0, 2, 3 have an adjustable check interval [L,R], measured relative to cₙ. Each starts with L = R = 0. Coincident boundaries buy nothing by default. Otherwise a visit inside the interval buys a check. Count 1 always skips. The only persistent shape variables are the six endpoint angles.

On a visit within 6° of either edge, the controller independently elects an audit with probability 1/4. An audit uses one fair coin to buy or skip, replacing the current decision. These two draws share one independent uniform number. The buyer follows the paid cue. The skipper follows its default. Given the observed arrival Y and purchase bit A, the signed update is

    u = 2(2A − 1)(Y − 0.75) − 0.10
    K(t) = max(0, 1 − |t|/6°)
    L′ = L − 0.15° u K(z − L)
    R′ = R + 0.15° u K(z − R).

The two proposed angles are clipped to ±30°. If they cross, both are placed at their midpoint. The controller leaves the endpoints untouched outside audits. After each ordinary street visit it updates the adviser's score and streak from that adviser's own observation.

Because an audit randomizes before seeing the cue, **E[u | current state, audit] = P(arrival if checked) − P(arrival if skipped) − 0.10**. The centering constant 0.75 cancels. This estimates immediate value. The controller cannot tell whether any particular purchase was necessary.

Before clipping, the change in center is 0.075° u times the **difference** between the right and left influences. The change in half-width is 0.075° u times their **sum**. Unequal pressure on the two edges can therefore rotate the region. No direction or destination is given to that update. In expectation each unconstrained edge follows a smoothed local gain weighted by how often states are encountered. There is no guarantee of convergence, optimality or discovery of a distant valuable region.

## A. Ordinary NGI 10 streets

Each of 32 independently seeded streams contains three blocks of 384 fresh histories. The paired policies share the street generator, advice, potential paid cues and random schedule. Each history has two advisers with 112–159 visits each. The four NGI 10 worlds are equally likely. Opinions restart with each history. Boundaries persist through both unannounced changes. Every purchase, including each paid audit, costs 0.10 against one unit per avoidable mistake. Ties cannot create an avoidable mistake.

| Hidden accuracy | Mean full width n=0 | n=2 | n=3 | Moving minus frozen cost per history ± SE |
|---|---:|---:|---:|---:|
| 95% | 8.22° | 0.60° | 3.41° | +0.925 ± 0.013 |
| 70% | 1.72° | 0.21° | 5.24° | −1.162 ± 0.025 |
| 95% | 8.13° | 0.76° | 10.09° | +0.794 ± 0.018 |

The widths are measured at the end of each block. The n=3 region continued to widen even during the weak period. On these streets the centered control performed slightly better than letting the centers rotate. Unusual streaks receive few trials and the center of a collapsed interval may have little exposure. For any n ≥ 1 the last alarm implies |x| > .05. Consequently the central ±1.24° is already empty of clean ordinary visits in those quadrants. Very short-range updates can stall even when checks farther away would be useful.

| Policy over 9,992,422 decisions | Checks | Avoidable failures | Total loss |
|---|---:|---:|---:|
| NGI 10 frozen, excluding its earlier training | 612,647 | 492,297 | 553,561.7 |
| Resize only, center fixed | 296,805 | 530,099 | 559,779.5 |
| Move both edges from scratch | 289,763 | 531,426 | 560,402.3 |
| Frozen with the moving policy's audits | 603,739 | 502,139 | 562,512.9 |
| Never inspect | 0 | 574,758 | 574,758.0 |
| Only the moving policy's paid audits | 104,459 | 567,577 | 578,022.9 |

The learner made 209,159 audits, of which 104,459 bought a check. Of those purchases, 73,422 overrode a planned skip. Another 30,849 audits withheld an intended check. The matched audit controls borrow the same intervention times and buy/skip coins from the moving policy. They are diagnostic comparisons and would need that schedule for independent deployment. Total endpoint travel was 17,556.60° across all streams.

## B. Can the learned intervals actually rotate?

A separate test presents known angular contexts directly. It isolates the boundary rule from the process generating adviser histories. These inputs include angles that a natural sequence of surprises cannot reach. This test measures response to an imposed asymmetry and does not establish that ordinary streets have that asymmetry.

Each block presents 8,192 locations per active quadrant per stream, uniformly distributed over ±8.5°. Exactly one road works. The default works with probability p(z) = 0.50 + 0.45 min(1, ((z−μ)/6°)²). The inspector independently selects the good road with probability q. A check is profitable where q − p(z) > 0.10. Only the grader knows μ and q. The participant sees the incoming angle, its randomization, the cue if purchased, and one arrival.

| Hidden q | Hidden μ | Optimal full width | Measured n=0 width | Mean center offsets for n=0, 2, 3 |
|---|---:|---:|---:|---|
| 95% | 0° | 10.58° | 13.60° | +0.01°, +0.05°, +0.10° |
| 63% | 0° | 3.10° | 1.41° | +0.05°, −0.08°, −0.14° |
| 95% | +2.5° | 10.58° | 14.44° | +3.28°, +3.43°, +3.36° |
| 95% | −2.5° | 10.58° | 16.96° | −2.03°, −2.08°, −2.14° |
| 55% | 0° | Empty | 0.89° | Residual widths of 0.89°, 0.70°, 0.61° |

All three mean centers moved in the new direction. They also overshot or lagged. Compared with allowing only resizing, moving centers saved 0.01458 ± 0.00030 loss per visit during the positive offset and cost an extra 0.00096 ± 0.00038 after reversal. The two arms may schedule different audits as their boundaries diverge. The negative-value control still retained a nonzero n=0 interval in 30/32 streams. Random probes and the delay in closing an obsolete interval matter.

### Follow-up on local range

A fresh 16-stream bank varied the triangular influence radius and audit neighborhood together. At 1.5°, 3°, 6° and 12°, the first block's mean n=0 width on the symmetrical fixture was 9.84°, 10.96°, 13.66° and 22.30°. The widest interval exceeds the entire 17° observed input support. A wide update can push edges into unobserved space. On ordinary streets the initial n=2 widths were 0.02°, 0.22°, 0.73° and 1.92°. The narrow version effectively froze n=2 and n=3. The range changes both what the clock observes and how far a reward can move an edge. These figures are exploratory. [Sensitivity summary](sensitivity.csv) · [Per-stream evidence](sensitivity_streams.csv)

## C. Can the phases themselves carry the changing boundaries?

[The local phase implementation](live.mjs) uses nine simulated Research 042 faces. One is the common reference, two carry adviser opinions and six carry the actual boundary positions. This isolates the storage mechanism. Retaining all four old base faces alongside the two opinions and six endpoints would require twelve faces at this allocation. It does not use the seventh face for both calibration and votes. No guarded edit or spring link is assumed here. The [integration study](../guard/README.md) is separate.

For 18 fresh histories the controller read ordered panel powers, measured the active edges, applied relative phase turns from the single observed result, turned all faces together by a random angle and ran 4,096 free updates after **every** visit. It reread the phase registers after each hold. Historical accumulators remained zero. Measurements used in grading were never given to the learner.

* All 5,066 decisions, invitations and audit assignments matched the scalar controller. There were 75 purchases, 297 avoidable misses and 76 audits split 66, 9 and 1 across the active quadrants. This short test verifies execution and retention. It is too small to reproduce the long-run learning curves.
* The largest observed endpoint difference was 8.51 × 10⁻¹³ degrees. The largest discrepancy in signed opinion was 6.50 × 10⁻¹⁵ or less. The largest drift during a common turn and hold was 3.11 × 10⁻¹⁵ radians or less.
* The test used 20,750,336 simultaneous free ticks, 24,472 controller panel reads and 152 endpoint writes totaling 7.89°. Opinion writes traveled 138,156.93°. Setup and opinion resets consumed 1,431.19° of travel. Nine initial pairs settled for 128 ticks each with one member discarded per pair. No energy or elapsed time is assigned to local rotations, arithmetic, registration, random draws or grading.

## Files and repeatability

Run from this folder under Command Prompt using Node 24.24.0 and the unchanged sibling studies and toy checkout.

~~~cmd
conda activate torment
node repeat.mjs
~~~

All seven evidence files replayed byte for byte. [bands.mjs](bands.mjs) contains the participant, [study.mjs](study.mjs) the grader and [panel.csv](panel.csv) the live visit trace. The state before an action is x,n. The endpoint columns l,r are the local post-hold offsets in degrees. In the statistical CSVs, c is center offset and w full width at block end. Paths record the fixture endpoints every 256 samples per quadrant. Paired SE uses stream-level mean differences with 32 independent streams, or 16 in sensitivity. A unit is one history on ordinary streets and one input in the separate angle fixture. Helped and harmed are retrospective grading against the default with the same prior state. They never feed the update.
