# A seventh triad for inspector calibration

**A-only feedback changed 25 of 32 paired decisions to inspect B before B produced any new evidence.** The receiving clock kept B’s earlier opinion throughout. This experiment assumes one shared inspector. It demonstrates the transfer mechanism, without establishing the inspector’s identity or the economic value of pooling.

[Paired B decisions](transfer.csv) · [Summary and first discrepancies](summary.json) · [Histories](histories.json) · [Visit log](events.csv.gz)

## One paired example

History 0 begins with B's score −0.0015826225280761719 and no prior surprise. The score is attainable from zero using evidence +++−−+− in the ordinary NGI 10 recurrence. For this controlled stress the initial state was directly prepared from those seven bits. Both branches send **word 623** on B's next turn. It requests an inspection and carries the negative default sign. The public recommendation is +1. The registered score and the request are the same in both branches.

| Prior A environment | Outer angle before B | Default | Decision for B | Route |
|---|---:|---:|---|---:|
| 95% inspector | 35.049° | −1 | Inspect | +1 |
| 70% inspector | 29.725° | −1 | Skip | −1 |

The two branches had identical street draws apart from inspector quality. The probe draw 0.4364 exceeded the suppressed-state probe probability of 1/8. No B outcome was available before the decision. Whether either action was good is a separate grading question.

## Design

The [controller](clock.mjs) uses the same four guarded faces as the NGI 08 radio study. Two inner opinion faces use NGI 10 score and streak quadrants relative to the second inner face. The seventh face stores the inspector angle relative to the second outer face. This role replaces provisional voting. All seven simulated historical 042 triads evolve independently during 4,096 free ticks after **every** visit and retain zero explicit accumulators. Each clock receives its own independent random common rotation before each hold. This preserves the relative measurement under a change of absolute bearing. Ordered panel references, aligned windows and a source address are supplied.

The invitation uses the [NGI 10 bands](../../NGI_10_20261225/sectors.json). The outer clock freezes default D from the received score sign and public advice before purchasing or observing C. It honors invitations if |sin θ| ≥ 1/2 with numerical allowance 10⁻¹². Otherwise it purchases one in eight invitations in expectation. After following a paid cue C and observing selected-road arrival Y, the seventh face turns by

    H = D C
    Z = H (2Y − 1)
    Δθ = (H cos θ − Z sin θ) / 64.

A skip leaves the angle alone. The existing return bit reports whether advice × route × (2Y−1) is positive. This lets the inner clock update only the addressed opinion. No unchosen outcome, inspector quality, held history, evidence sums, persistent probe counter or scalar angle enters this policy. Only current-visit values are cached. The grader and the independent scalar control have separate state. The angular update, deadband, initial 30° and 1/8 probe rule are supplied choices. The absolute-sine rule can confuse opposite calibration slopes, so this test is restricted to the specified quality regimes. It establishes no convergence result.

### Transfer stress

The [grader](episode.mjs) runs 32 matched pairs with 96 A opportunities each followed by exactly one B opportunity. Every A turn represents a fresh neutral opinion, deliberately producing an invitation on every visit. The seventh face retains its angle across those resets. Of the 3,072 A visits per branch, the clocks bought 2,444 checks at 95% and 663 at 70%. These additional measurements and resets are charged below. The controller received no switch, quality or fork label. A is helpful on 95% of unique-road visits and B on 35%. A check of B is the first chance for B’s inspector to affect this branch directly. In each pair the invitation, B prior, default, advice and exploration draw agree before that check.

* B was inspected in 29/32 strong and 4/32 weak branches. The decision switched only toward fewer inspections after the weak exposure. Four pairs bought in both conditions, 25 bought only after strong and three never bought.
* The B phase drifted at most 3.34 × 10⁻¹⁵ radians before its first choice. The initial score was deliberately close to zero to test the radio's sign sensitivity. This concentrated design does not estimate population frequencies.
* In 24 additional ordinary mixed histories, both scores evolved for 96 visits per adviser without forced resets. A's helpfulness switched from 95% to 5% halfway through. B stayed at 5%. Inspector quality ran 95%, 70%, 95% for 32 visits per adviser in each block. The policy received no markers. The 4,608 decisions included 356 invitations, 212 checks and 258 avoidable errors.

Ordinary streets have 80% unique-road visits and 10% each simultaneous early or late arrival. Tie cues are independent fair coins. Errors count only misses when one road worked. The same street evaluated the numerical control's own selected route after its decision.

## Preserving the sign of zero

The old packet uses two words per quantized forecast, one for each invitation state. For scores in [−1/310, 1/310), ideal half-up rounding sends forecast zero. A negative nonzero prior in that bin would silently change the default. Here the sender assigns reserved words 622 and 623 to negative defaults rounded to zero, respectively without and with an invitation. All other packets preserve their earlier meaning. Word 624 is invalid. The receiver recovers the sign and the old rounded forecast independently. [The tests](run.mjs) exercise all 624 assigned word round trips. Only 623 is required in clean operation with these invitation bands, since nonzero streaks imply |x| > 0.05 and tiny ordinary scores invite at count zero. Both words are allocated for compatibility with other invitation rules. The seventh-face voting protocol previously used these words in a separate mode.

The old packet lost the default on 32/32 weak B stress visits. The 28 skipped decisions then took the opposite route. On four paid visits the route agreed but H changed sign, altering the inspector update. On the smaller, ordinary 2,304-visit legacy control no such default was lost. These are distinct test distributions.

The scalar and geometric learners both treat x ≥ −10⁻¹² as a positive default sign. Without that allowance in the geometric learner, history 0 event 4 read −1.8569 × 10⁻¹⁶ from a prepared zero. This changed the uninspected route. The first purchase disagreement was event 13. The deadband solves this numerical problem by convention. A true negative score can also fall inside it. For example, 42 successive votes in [summary.json](summary.json) under nearZero give the exact rational

    −13913152574728373951923569 / 85070591730234615865843651857942052864
    ≈ −1.63548 × 10⁻¹³.

The witness uses integer updates p′ = 7p + b d, d′ = 8d from 0/1, with signs found by matching two 21-vote sequences. Thus the adopted tolerance does not universally reproduce strict mathematical sign. No such genuine subband value occurred in the clean sample.

## Guard, precision and cost

The old valid fixtures come from the NGI 08 clean table, with 32 evenly indexed preparations. The earlier edit and undo use the full guarded proposal, forward radio, return, and grant. Audits examine both phase gaps, recovered interval edges, width payload, signs, primary gains, edited gains, 5° margins and the unaffected opinion. Undo restores the four original signs and two primary gains. Other gain magnitudes can differ after undo.

Across **10,816 clean decisions**, all 6,564 invitations, 3,352 purchases and 642 avoidable mistakes matched the independent scalar run visit by visit. All 88 guarded undos passed. Minimum edited margin was 5.0733°. Maximum base-gap drift was below 2.67 × 10⁻¹⁵ radians, reconstructed edge error below 1.74 × 10⁻¹⁴, inspector angle error below 3.89 × 10⁻¹⁵, and untouched phase displacement below 3.11 × 10⁻¹⁵ radians. The maximum displacement of the three auxiliary registers over undo was 2.23 × 10⁻¹⁶ radians or less.

| Stress against the ideal numerical policy | Visits | Default disagreements | Purchase disagreements | Route disagreements |
|---|---:|---:|---:|---:|
| Original packet on weak transfer | 3,104 | 32 | 0 | 28 |
| Original packet on ordinary mixed traffic | 2,304 | 0 | 0 | 0 |
| No zero tolerance, strong transfer | 1,164 | 501 | 593 | 293 |
| 10-bit rounded local angle reads, weak transfer | 1,164 | 10 | 29 | 22 |
| Inspector shifted +5° before B, weak transfer | 1,164 | 0 | 11 | 4 |
| Inspector shifted −5° before B, strong transfer | 1,164 | 0 | 1 | 1 |

All 92 stressed runs still passed their guard and rollback checks. A correct legacy map can coexist with an incorrect inspection. The ±5° perturbations move only the seventh face immediately before B. The 10-bit stress rounds policy readings, including setup and reset, to the nearest 2π/1024. Audit measurements remain full precision.

Clean visit accounting follows.

| Resource | Amount |
|---|---:|
| Six-window forward frames | 10,816 × 150 ticks |
| Reverse feedback bits | 10,816 × 25 ticks |
| Travel and inspection time | 114,864 ticks |
| Disconnected retention | 44,302,336 ticks |
| Registered policy reads including enrollment and resets | 38,792 |
| Score writes | 10,816 turns, 2,154.20 rad |
| Seventh-face writes | 3,352 turns, 24.97 rad |
| Prepared angles | 264 turns, 394.67 rad |
| Additional A resets | 6,080 turns, 329.74 rad |
| Imposed bearing changes | 75,712 turns, 118,890.12 rad |

Radio counts include propagation through the historical spring. There is no additional frame for the split zero. The grader supplies one independent uniform probe draw per visit, two uniform bearing draws per hold and simulated traffic. Each auxiliary angle uses one registered three-power measurement per read. The 38,792 policy reads exclude audit-only probes, including 21,720 guard checks. Each fixture also requires the older pair setup with 128 settling ticks per pair, 8,196 lesson ticks, two 325-tick guarded exchanges and two 4,096-tick holds. The three new faces join after the guarded edit using three individually settled pairs whose other partners are discarded. No energetic cost or additional latency for turning and measuring is assumed.

## Repeat

Use a Conda-enabled Command Prompt in this directory with Node 24.24.0 and its sibling research checkout present.

~~~cmd
conda activate torment
set GUARD11_VERIFY=1
node run.mjs
~~~

The verifier compares all four evidence files byte for byte. Clear the environment variable to regenerate. [events.csv.gz](events.csv.gz) uses zero-based history h and event, adviser k = 0 for A and 1 for B. Quality and tie belong only to grading. Probe is the public uniform draw, physicalX is the full-precision decoded score, sensedX is the policy read, and all angles are radians except explicit degree fields. Scalar values are control outputs. [transfer.csv](transfer.csv) pairs B outcomes before feedback. Its angle columns use degrees.
