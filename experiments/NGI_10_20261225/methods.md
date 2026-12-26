# NGI 10 · Methods, controls and limits

[Overview](README.md) · [Open replay](Doubt.html) · [Pre-test design](plan.md) · [Design hashes](design.sha256)

## What an adviser score means

The opinion is a signed estimate x in [−1,1]. With advice a and chosen route r in {−1,+1}, Y records whether the chosen route arrived on time. The controller observes

    b = a r (2Y − 1)
    p = (1 + a r x)/2
    |Y − p| = (1 − b x)/2
    x′ = (7x + b)/8.

A successful trip against A gives b = −1. A failed trip against A gives b = +1. With exactly one functioning road, b equals a times the good road no matter which route was chosen. With two equal outcomes there is no such inference. In particular the chosen action can influence the later score during a closure. Identical check schedules at 70% and 95% can occur because changed cue quality only affects unique-road choices and those give the same b.

An ordinary surprise uses the strict bx < −0.20 − 2×10⁻¹² test. Set the count to zero on a non-surprise and after four. The baseline inspects for |x| ≤ 0.32 + 10⁻¹² or a count of at least two. The [audit](audit/README.md) derives the four-event limit for unrounded updates and the original 511-level transmitted forecasts. Individual events can differ across forecast precisions. The limit concerns uninterrupted ordinary updates. It does not cover a paused score, a trial, a different rate or every fault.

## What was kept apart

1. [Supplied pilot](pilot10.mjs) on the NGI 09 viewer and local Research 042 modules, repeated against [pilot.txt](pilot.txt). The 32,768 original flags, 8,192 storage holds, 244 vs 530 post-restoration errors and quota comparisons reproduced. The handoff used a strict 0.32 check and a known final visit in the quota arm. The main extension follows the original inclusive boundary and hides the horizon.
2. [Raw audit and independent replication](audit/README.md) on 2,048 new histories per NGI 09 branch. This uses the original landscape. These histories do not train the new policies.
3. [Training](train.mjs) and [main evaluation](study.mjs) use [new streets](streets.mjs), [an isolated participant](decide.mjs) and [a separate grader](cases.mjs). The main study and initial online design were fingerprinted after training and before the fresh bank. The check-only learner, angle compilation, phase consistency flag and repeated final return are exploratory follow-ups.
4. [Six simulated triads](angle/README.md) test the original relay with a count and an invitation. [Seven simulated triads](trial/README.md) test the extra outer vote register on another set of forced exposures. Neither implements the entire numerical grid. The extra angle replay repeats the learned six-triad visits and supplies no new independent histories.

## Hidden forks and cost

The training seed is 72821001 and the test seed is 384910027. Each deterministic history has two independently oriented advisers. Visits to A and B are interleaved in random order, with a shared length of 112–159 **per adviser**. Normally either both succeed (10%), both fail (10%) or one succeeds (80%). When one succeeds, the probability that the recommendation points to it is 95% for a helpful source and 5% for a reversed one. A paid inspector independently finds the successful road with probability 0.95 or 0.70 on unique-road visits. Its suggestion on ties is a fair coin. Only the paid arm receives the suggestion. The clock sees one arrival.

A changes at an unannounced zero-based A visit 56–79. In the main challenge the first four affected visits have unique roads with evidence opposing A’s original direction. This guarantees four opposing bits. A weak incoming score or a streak already in progress can still prevent four aligned alarms. Then A stays reversed, goes back to normal, or goes back with both roads closed for eight A visits. The steady control has no disturbance. The stochastic version removes forced evidence and uses ordinary reversed reliability during the first four visits.

The generator fixes the visible suggestion before constructing the road outcomes. All policies see matched external draws. Each source keeps a separate purse. In the 388 combinations and 107,737,512 simulated decisions, exact matching covered 14,192,846 A comparisons through the shared four visits and 40,401,567 comparisons of unaffected B. These counts include repeated policies and settings. The sample size for a paired comparison is **1,024 histories**. A grader also compares steady A before the cut. Inputs, requested and paid checks, observed flags, route, arrival, votes, stage, count and exact updated score are compared within the relevant histories. Ground truth never enters the policy. The controller can infer its own visit count.

Total loss equals avoidable failures + price × checks + 0.01 × context reads. A failure when both roads were closed is late but unavoidable. An unused check does not spend a token. A fixed purse contains 16 per adviser. Refill starts at two per adviser, adds one each eight subsequent visits and caps at four. Neither spends remaining checks just because a history is ending. The frozen control updates for 32 visits per adviser then stops writing and never pays. The habit control always updates and never pays.

## How check value was learned

For each pre-choice state bin, randomized fair invitations estimate the immediate benefit of buying an inspection and following it. Each row in [training.json](training.json) is [skipped visits, skipped arrivals, checked visits, checked arrivals]. Let N and Y be the two counts in an arm.

    gain = (Y_check + 2)/(N_check + 4) − (Y_skip + 2)/(N_skip + 4).

Buy if gain exceeds the price. The fixed prior shrinks each arm toward one half. An empty bin has zero estimated gain. State is the cross of magnitudes ending at .20, .32, .60, .80, 1 and counts of 0, 1, 2+. Training used 556,296 visits across 2,048 histories. The paired lower-accuracy fit used the same invitation and street draws. The numerical model has 15 × 4 training counters, or 15 stored gains once frozen. The pooled control ignores the state, learns a benefit of about 0.017 at high accuracy and buys nothing at price 0.10. The controller estimates immediate advantage, without optimizing later state transitions or future budget scarcity.

At price 0.10 and high accuracy, for |x| ≤ .20 the estimated benefits are 18.3, 7.4 and 28.5 percentage points for counts 0, 1 and 2+ respectively. A weak score alone does not dictate the same action after each history. A single contradiction may arrive while a previously strong opinion is still quite useful. No theory of intelligence follows from this pattern.

### From values to an angle

With ρ = √3/2, v = ½ arccos(ρx), encode counts 0,1,2,3 at v, π−v, π+v, 2π−v. A decision band |x| ≤ m gives endpoints by evaluating the appropriate branch at ±m. [The compiler](sectors.mjs) uses the learned central intervals for this table and price. For n = 2 or 3 the selected cells extend to .60. Clean reachable magnitudes satisfy |x| ≤ 2(7/8)ⁿ−1 ≤ .53125 for those counts. Thus the band covers every such clean state. The table never selects count 1 at this price. Registered orientation and six calibrated endpoints are required. The arcs do not describe physical gate opening times.

Rounding only the six endpoints to 8-bit angles changed 504 of 49,421 tested grid decisions. At 12 bits it changed 16. At 16 bits it changed none on the sampled grid. These are deterministic probes with step 0.0001 over score ranges consistent with the count bounds. The sample includes possible states without proving every point is reachable. Boundary disagreements remain possible between samples. The live six-triad control also tested finite reads, noisy writes, signed references and angular travel.

## When the clock pays for the evidence

[Online](online.mjs) tracks 32 independent streams of 256 histories in eight blocks. Only the inspection-value table persists across histories. Every visit has probability 1/8 of a randomized decision, equally split between inspect and skip. These probes alone update the table. A rolling variant keeps the most recent 128 probes per cell. The two-surprise probe control follows the same randomized assignments. Another control sends training observations to random cells. The fixed policies use separate pretraining. The clocks receive no warning when quality drops after block four.

| Extra loss per history relative to ordinary two surprises | Block 1 | Block 4 | Block 5 | Block 8 |
|---|---:|---:|---:|---:|
| Fixed 95% table | −0.78 | −0.88 | −3.02 | −2.88 |
| Online from scratch | +3.08 | +1.15 | +1.76 | +0.91 |
| Most recent 128 probes per cell | +3.54 | +1.82 | +1.81 | +0.75 |
| Two surprises with the same probes | +1.51 | +1.47 | +4.17 | +4.18 |
| Random cell control | +6.19 | +2.87 | +0.30 | +0.25 |

Buying fewer checks can itself be beneficial when the inspector deteriorates. The random-cell control even beat the online learner late. At 70% accuracy the separately trained table bought nothing for 0.10. In the fresh brief branch that cost 17,154 against 18,285.2 for the transferred 95% table and 21,544.2 for the two-surprise baseline. The no-check policy incurred 568 more misses of a uniquely good road than the transferred policy. The price determines the ranking.

### Can a clock learn solely from the checks it bought?

[An exploratory learner](checks.mjs) tried assigning zero credit if the paid recommendation agreed with its own default and +1 or −1 for an arrival or miss after changing route. This is the exact immediate improvement on unique-road visits. On a tie the true improvement is zero. For a paid check its mean bias is

    P(both work and route changed) − P(both fail and route changed).

Conditional balance of the two terms would remove that bias in expectation. The outage branch violates it. In the mixed high-accuracy stream the learner credited 11,702 units where the grading total was 13,853. Its total loss of 123,770.8 exceeded the ordinary baseline’s 120,951.2. In the all-success tie stress, credited gain rose to 79,820 against 39,586 true. With all-failure ties, the estimate was −984 against +6,036. A controller that rewarded every successful check regardless of whether it changed the route purchased over 2.2 million checks in the mixed stream.

These are separate streams of 32 × 256 histories for each condition. The check-only estimate divides signed credit by paid count plus four and adds paid probes with probability 1/√(1 + prior cell visits), or 1/64 in the rare arm. The mixed bank called “balanced” has balanced ordinary ties plus the explicit outage cases. The two skew tests use the lasting and brief branches only. The grader logs genuine improvement using hidden outcomes, away from the learner. [Block results](checks.csv) · [Per-clock results](checks_detail.csv)

## Trial, recovery and failures

A trial reconstructs the old magnitude from four normal updates and parks it. At the next applicable visit the controller must pay for a check. Denial or an old-sign vote ends the trial immediately. Otherwise it tests the opposite direction unchecked for three visits. Three or four votes in four commit the reversed parked score. Anything weaker restores the original. Normal count updates pause during the trial. The numerical policy stores a step, a vote count and the parked score per source. The [live version](trial/register.mjs) encodes the phase and step internally and two independent temporary vote slots in one extra outer angle. It assumes all checks are available. The earlier protected edit and undo are governed separately by the NGI 08 guard. A provisional score write never rewrites that protected map.

In the primary restoration branch the reversible policy started 485 trials across both advisers. 343 cancelled on the first vote, 115 restored after a longer test, 26 committed and one was pending at the horizon. Of those commitments 15 disagreed with the direction at commitment. [The first such mistake](failures.json) is brief history 9. Three ordinary contradictory bits arrived before A changed. The fourth came on the first disturbed visit. The next three supported reversal. The final vote opposed it, just as A became reliable again. The 3/4 rule still replaced +0.86 with −0.86. A count of surprises is a poor clock for the start of a hidden event.

Over the next 12 visits to A after restoration, trial minus automatic reversal was −0.624 ± 0.038 errors per history and trial minus gradual two was +0.285 ± 0.027. Errors were 932 vs 685 (trial vs gradual) with a fixed purse and 1,082 vs 847 with refill. Fixed trials cancelled 43 times for lack of credit, refill trials 26. In the unrestricted brief branch mean lag to first paid check from the cut was 1.73 A visits for the gradual rule and 1.82 for learned checks. Recovery is the start of four consecutive correct default orientations after the disruption, including provisional orientations and ignoring any paid overrides. Mean recovery delays for automatic, provisional, gradual and learned were 3.45, 1.47, 1.26 and 1.25 visits. All 1,024 recovered in each. In the lasting branch the frozen control failed to recover in all 1,024. Recovery is observed for up to 24 visits. Six short outage histories ended after 21–23 observations and all recovered before observation ended.

The optional sensor reads simultaneous failure before each decision, detects 90% in expectation with a 2% false alarm rate, and costs 0.01 every visit. A flag freezes the opinion and suppresses the check. During the 8,192 deliberately blocked A visits it flagged 7,350 and reduced purchases from 7,619 to 823 for the gradual baseline. In the entire outage world it also raised 4,893 false flags. Total loss increased from 16,058.4 to 17,135.54. The extra channel contains information about the environment and costs more than it saves here. It does not diagnose adviser intent.

## Communication and auditing

The 150-tick frame has 625 available words. A 311-level forecast and invitation use 622 words. Three remain for the temporary protocol. An ordinary 25-tick reverse bit suffices for b. The trial verdict replaces that bit on the final trial visit. A visit costs 150 + 25 + 10 + 2 per paid inspection + 4,096 free updates. The six-triad score-and-count writes move about 4.93 times as far as score-only writes on these trajectories. Phase measurements and algebra have no energy model. Registered panel order, addressing, synchronized windows and local thresholds are supplied.

* A paired half turn leaves cos(2θ) unchanged but moves the count by two. A consistency test from the current score and count caught 23 of 26 altered invitations and both altered routes. It missed all 14 changed invitations and both changed routes under a paired 5° slip. [Limits](angle/limits.json)
* The first corrupted final return restored when it should have committed. Systematic final-return substitutions increased errors from 55 to 91 on 796 visits. Three returns plus majority voting restored 55 for one bad copy at 50 extra ticks per verdict. Two bad copies again produced 91. The stress replaces valid-looking received counts after propagation. [Trace](trial/firstFault.csv)
* [Six-triad accounting](angle/README.md) and [seven-triad accounting](trial/README.md) document motion, reference assumptions, hold timing, untouched opinions, retained phase gaps, old edit sign, gain and margin checks and undo. Every clean numerical match is evidence of implementability.

## Reading the files

[results.csv](results.csv) sums histories. [paired.csv](paired.csv) reports participant minus named control, per history, paired SE using the sample standard deviation of within-history differences divided by √1,024. The online SE uses the 32 independent stream means. Repeated worlds and visits are dependent. The comparisons are descriptive with no multiplicity adjustment.

[histories.csv.gz](histories.csv.gz) contains 397,312 rows. The condition key gives the street generator, inspection accuracy, purse, price and policy. In [cases.mjs](cases.mjs), paid differs from asked by denied requests. Help, harm and neutral grade the immediate difference against the uninspected default at the same state. These are unavailable to training. Errors are avoidable. Misses include both-late ties. Berrors and wrongPlus/wrongMinus split out B or the chosen road. During4 and next12 use A only. FalseCommit grades the latent direction on that visit, including ties. Oppose counts unpaused votes after the first trial check. A sensor pause can still take the provisional road. Delay and lag are summed over recovered and firstCheck respectively. FirstDiff is the sum of the first observable divergence offsets plus one versus lasting, with zero for no difference. Use lag and delay to estimate latency.

[Return to the overview](README.md) · [Replay script](repeat.mjs)
