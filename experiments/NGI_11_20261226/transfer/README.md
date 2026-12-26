# NGI 11 · Can A teach B about the inspector?

**A’s observations changed the first B decision while every bit of B’s adviser opinion stayed fixed.** The transfer was useful under shared quality when A had already bought enough evidence. It harmed B when B was secretly switched to a strong inspector. With ordinary invitations during the same 256 A visits the mean saving was close to zero.

[Single decisions](single.csv) · [Exactly equal budgets](budget.csv) · [Exchanged invitations](shuffle.csv) · [Exposure costs](exposure.csv) · [Matched examples](checks.json)

## A success and a failure

* History 7. B’s stored opinion was +0.043356 with zero prior surprises. A’s 256 checks moved the seventh angle from 36.41° to 23.10°. B skipped the first invited check and arrived on time. The frozen controller paid and missed. The shared inspector was at 70%.
* History 49. B’s opinion remained +0.293740 after two surprises. A moved the calibration from 37.54° to 12.01°. With a 70% inspector both checking and skipping missed. Change only B’s inspector to a 95% replacement and the purchased cue now succeeds. Blind transfer still declines the check because its entire pre-choice record is identical. A controller given the change of identity kept the old high prior and arrived.

Those examples were selected after scoring. The learner only ever sees an outcome for its own route. Results for the other policies come from matched forks in the grader.

## First B invitation

The [design](design.md) specified 16,384 independent histories, one B purchase decision per history per policy, cost 0.10 per purchase and 1 per avoidable error. Every arm has both advisers use the same 95% inspector initially. B’s next invitation is selected before A learns anything new. The comparison is conditional on an invitation, so a fixed NGI 10 policy buys on every test row. A and B receive different recommendations, roads and inspector randomness. Sharing means the inspector has the same quality in the two streams.

| Inspector assignment after warm-up | Blind purchases | Blind errors | Fixed errors | Blind minus fixed loss per B ± SE |
|---|---:|---:|---:|---:|
| Shared, half strong in expectation | 9,684 | 2,222 | 2,321 | −0.04694 ± 0.00290 |
| Independent draws of quality | 9,684 | 2,837 | 2,228 | −0.00372 ± 0.00263 |
| Opposite qualities | 9,684 | 3,506 | 2,204 | +0.03857 ± 0.00228 |
| B receives a new strong inspector | 9,684 | 1,910 | 607 | +0.03864 ± 0.00228 |
| Shared inspector, B’s advice suddenly reverses | 9,684 | 4,486 | 2,321 | +0.09125 ± 0.00313 |

The held pre-A calibration made 16,331 B purchases and 2,328 errors in the shared arm. Never checking made 3,788 errors there. The blind rule saved 0.04704 ± 0.00290 against held and 0.03647 ± 0.00291 against never checking. In the weak shared subset alone it lost to never checking, with 1,903 vs 1,887 errors and 1,501 vs zero checks. The benefit came from separating histories of different quality.

**Identity routing is supplied in this comparison.** The routed arm uses A’s new angle when given the same identity and the initial held angle otherwise. In the replacement arm this reduced errors to 618 at 16,331 purchases. The prior is a strong prior inherited from the original inspector. It has no evidence for the replacement’s actual quality. Renaming both identities together gave identical results in every shared history. Opposite quality and physical identity are distinct hypotheses. No identity classifier is trained in this folder.

Why can even accurate quality transfer hurt? Suppose the conditional chance that the default works on unique roads is d. On this test’s next B visit, ties are independent, unique roads occur with probability 0.8 and checking changes expected loss by

    0.10 − 0.8(q − d).

A worthwhile check requires q > d + 0.125. The pre-choice angle can inform q. It does not reveal an abrupt change to d. This calculation uses the generator’s assumptions and is outside the participant.

## Equal spending

The pre-specified allocation test pairs disjoint histories and pays for one of their two eligible B checks. Both opinions are ready before either B outcome. Each controller ranks its two pre-choice absolute sine readings. Frozen invitations are tied and use a fair coin. This adds a comparator and a second ready history, so its unit is the pair. [budget.csv](budget.csv) reports costs and paired standard errors per pair.

| Quality link | Pooled errors | Held errors | Random errors | Pooled minus held loss per pair ± SE |
|---|---:|---:|---:|---:|
| Shared | 2,617 | 3,035 | 3,088 | −0.05103 ± 0.00586 |
| Independent | 2,966 | 2,979 | 3,063 | −0.00159 ± 0.00583 |
| Opposite | 3,368 | 2,962 | 3,067 | +0.04956 ± 0.00582 |
| New strong B inspector | 2,159 | 2,185 | 2,265 | −0.00317 ± 0.00503 |

All columns spend exactly 8,192 checks. A small raw difference from random in the independent arm was also present for the held angle. The held comparison better isolates what A added.

An **exploratory shuffle** exchanged the final check/skip choices including probe coins within each pair, preserving the exact number of B purchases. This tests whether the original rule placed its checks well, without adding a ranking operation to the original rule. The grader uses each history’s fixed and no-check fork for this comparison.

| Link | Purchases in each arm | Original errors | Exchanged errors | Original minus exchanged per B ± SE |
|---|---:|---:|---:|---:|
| Shared | 9,684 | 2,222 | 2,907 | −0.04181 ± 0.00290 |
| Independent | 9,684 | 2,837 | 2,880 | −0.00262 ± 0.00282 |
| Opposite | 9,684 | 3,506 | 2,863 | +0.03925 ± 0.00275 |
| New strong B inspector | 9,684 | 1,910 | 1,905 | +0.00031 ± 0.00243 |

With a replacement of constant high quality the original rule spent too little. The near-zero shuffle contrast indicates the assignment of its remaining purchases was uninformative.

## What the evidence cost

The prelude used 4,372,288 inspections and made 174,699 avoidable errors across the 16,384 histories. The 256-purchase exposure added 4,194,304 inspections and 588,478 errors on A. The natural policy over 256 visits purchased 89,856 and made 177,967 errors. Those same preparation and exposure records are shared across the B controls. Their costs are separate from the B-only contrasts.

| A observations after warm-up | Mean A purchases | Shared B loss difference vs frozen ± SE |
|---|---:|---:|
| First 16 paid | 16 | −0.00170 ± 0.00053 |
| First 64 paid | 64 | −0.02151 ± 0.00201 |
| First 128 paid | 128 | −0.03835 ± 0.00270 |
| All 256 paid | 256 | −0.04694 ± 0.00290 |
| Ordinary invitation rule over 256 | 5.48 | −0.00007 ± 0.00034 |

At 256 forced purchases the inspection price alone is 25.6 per history. A saving of 0.047 on a single B decision cannot justify acquiring those observations solely for B. The study tests reuse of evidence acquired for another purpose. Across ordinary sparse exposures the pooled H/Z diagnostic still estimates strong and weak quality at 95.03% and 69.41%. Those totals combine thousands of histories. An individual learner did not have those totals.

## Stress tests and first moments

[Moments](moments.csv) show subgroup results. In the forced shared condition, H/Z gave estimated quality 94.98% and 69.94% separately. Before the one-in-eight probe, 8,183 of 8,186 strong histories and 530 of 8,198 weak histories enabled B. Reversing A’s initial orientation at exposure onset left a saving of 0.04710 ± 0.00289 after A had time to relearn. A weak A source (.52) reduced the saving to 0.00634 ± 0.00149. Converting all A ties to failures with independent fair cues retained a saving of 0.04600 ± 0.00286. Forcing every such cue to follow A’s original orientation reduced that to 0.00057 ± 0.00033 and drove the weak inspector’s raw diagnostic to 96.8%.

When A’s unique-road accuracy is 50%, its default has zero expected alignment. With over four million purchases the summed H and Z were 226 and −136. Both quality subgroups separately gave raw ratio estimates outside the probability range. Nevertheless, 90.6% of strong histories vs 82.1% of weak ones enabled the angle gate. A zero first-moment vector does not guarantee identical angle fluctuations. For a current angle θ the rule has the exact identity

    Δθ² = [1 − sin(2θ)(2Y − 1)] / 4096

before wrapping, because H² = Z² = 1 and HZ = 2Y−1. At zero alignment the conditional mean step vanishes under the pilot assumptions. Its second moment can still differ with the paid arrival rate. This suggests why threshold crossings can differ. Arrival rate is also sensitive to ties. This exploratory observation does not establish identifiable quality at zero alignment.

## Protocol and boundaries

1. Use seed 92113601 plus 523 times the history index with the [NGI 10 generator function](../../NGI_10_20261225/streets.mjs). Give each adviser an independent random orientation. A’s original orientation works with probability .95, B’s with .75 on unique roads. On 10% of visits both roads work, on 10% neither works. Unique-road inspector accuracy is q. Tie suggestions are fair except in the biased case.
2. Initialize both scores and counts to zero, the seventh angle to 30°. Buy the first 128 visits to A, then at least 128 to B through the last update before an eligible invitation. This selection uses only the pre-choice measured score and count. Preserve the B opinion while A supplies calibration. The new quality is sampled .95 or .70 with equal probability. B uses that quality or a different assignment as specified. The same draws underlie all matched policy comparisons.
3. [The participant](learner.mjs) reads the signed phase, reconstructs the default with tolerance 10⁻¹² at zero and chooses whether to pay before seeing the cue. Paid visits always follow that cue. The angle changes by (H cos θ − Z sin θ)/64 only after a paid outcome. B’s test is a single read and choice without any feedback update. The ordinary gate honors eligible invitations when |sin θ| ≥ 1/2 (tolerance 10⁻¹²), buying with probability 1/8 otherwise. This policy, the invitation bands and calibration rate were supplied. No policy condition receives true q.
4. The blind angular controller needs two opinion phases and one calibration angle, plus the assumed four protected bases and signed references. A held comparison freezes the pre-A calibration. Identity routing here uses a saved angle in addition to the current one and an explicit identity equality bit. The grader and scalar control are separate. Fixed and never-check B controls use the same prepared backgrounds. The B sign was aligned with its initial orientation in 15,089 histories. Only the grader uses that fact.
5. [Checks](checks.json) cover 245,760 first-B decisions (15 conditions × 16,384 histories) and 53,739,520 repeated A updates. B remained bit-identical throughout. Angular decisions matched the independent scalar score/count and unwrapped angle recursion. The largest final score and angle discrepancies were below 2.8×10⁻¹⁵ and 6.5×10⁻¹⁵. This is direct numerical angle manipulation. The separate guard study covers the simulated spring. There is no efficiency or intelligence advantage shown over numbers.
6. Each standard error is the sample deviation of within-history differences divided by the square root of the number of histories. Allocation and shuffle use disjoint pairs instead, with shuffle normalized per B. Arms and conditions reuse backgrounds. These contrasts are descriptive, with no adjustment for multiple comparisons.

## Reproduce

From this directory in a Conda-enabled Windows Command Prompt using Node 24.24.0 and the existing NGI 10 sibling, run

~~~cmd
conda activate torment
set TRANSFER11_VERIFY=1
node run.mjs
node shuffle.mjs
~~~

[run.mjs](run.mjs) and [shuffle.mjs](shuffle.mjs) check eight saved files byte for byte. Clear the verification variable to regenerate. In [histories.csv.gz](histories.csv.gz), paid, arrivals and errors contain five digits in order pooled, routed, held, fixed, skip. In [paired.csv.gz](paired.csv.gz), the four digits cover the same first four policies and the chosen history is indexed 0 or 1 within each pair. Preserve leading zeros. H and Z are grader-only totals over the A exposure. “weakA” and “strongA” in the summary denote the inspector’s quality during A exposure.
