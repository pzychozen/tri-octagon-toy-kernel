# Keeping an opinion while testing its opposite

A local NGI 10 mechanism test. This arm gives the outer clock **one additional triad**, bringing the total to seven. The inner clock retains the original score and the stage of a trial. The outer clock carries a proposed sign and the votes for it, separately for A and B. The four guarded faces keep their original job. This is a designed extension using the existing Research 042 spring, registered panel readings, NGI 08 guard and NGI 09 coexistence procedure.

## A check can succeed for the wrong reason

In [paired.csv](paired.csv), history 1, the original score is +0.953636. Four contradictions trigger a trial. At A visit 27, a paid check recommends the opposite road, and it works in both the lasting and the brief worlds. In the brief world **both roads would have worked**. Only the grader knows this. The next three choices come from the outer provisional sign, with no further checks. They succeed three times in the lasting world and fail three times in the brief world. At visit 30 the first clock pair commits −0.953636 and the second restores +0.953636. The failed trial cost three avoidable mistakes.

## Protocol and resources

1. Use the ordinary four-quadrant score and count on the two extra inner faces. Request a check for |x| ≤ 0.32 + 10⁻¹² or at least two consecutive surprises. The alarm uses bx < −0.2 − 2×10⁻¹² with b = advice × route × (2 arrival − 1). Update by (7x + b)/8. After four consecutive alarms, reconstruct the old score as sign(x) × ((1 + |x|)(8/7)⁴ − 1). This inversion needs four ordinary uninterrupted writes and reliable readout.
2. Park that score in a gap between normal branches. At pending visit j = 1…4 the angle in degrees is 90(j−1) + sign(x) × (3 + 36(|x|−0.75)). The reachable magnitudes exceed 0.79125. Each parked angle is within 12° of a quadrant boundary, compared with at least 15° for normal scores. The decoder cuts at 13.5°. No saved scalar score, counter or trial flag survives between visits in the live controller.
3. Forward words 0…621 carry the normal 311-level score plus a check bit. Words 622 and 623 signal a pending positive or negative original opinion. Buy a check immediately. If the resulting b supports the original, restore it. Otherwise park the opposite sign at the outer clock. The next three forward words for that adviser are all 624, so the outer clock must read its own sign. The original sign is absent from these words.
4. After r = 1, 2, 3 trial visits with m votes supporting the proposed sign, a nonempty outer slot equals r(r−1)/2 + m, plus six for a negative proposal. The first vote must already support the proposal. Zero means empty. One local angular coordinate holds the two slots at 2π(A + 13B)/169 relative to the second outer face. Candidate signs and tallies for both advisers coexist. A write for A decodes and repacks B.
5. On the fourth trial visit commit the opposite sign only with at least three votes in four. Otherwise restore. In either case clear the streak and provisional state. The ordinary 25-tick return bit reports b > 0 until this last visit, when it reports the decision. An undecodable frame or a mismatch between trial mode and the outer slot aborts this simulation. The extension assumes synchronized addressing, ordered local references, every requested inspection available, and no precision or timing faults except in the specified probes. The decisions are programmed. There is no claim that the triads discovered this policy.

Each visit uses 150 spring ticks, 10 task ticks plus 2 per check, 25 return ticks and 4,096 disconnected ticks. Independent random turns of each clock as a whole precede every hold. The seven triads evolve throughout with their accumulators zero. The optional three-copy final return costs 50 extra ticks and a temporary majority count. No demonstration of autonomous synchronization is implied.

## Stress design and outcomes

The grader generates 32 sets of matched histories. A is consistently helpful or consistently misleading before an unannounced cut after 23–30 visits. Four unique-road contradictions guarantee the rare fourth event in the first three branches. The next visits either continue the reversed trend, restore the original trend, or close both roads for eight visits before restoration. In the constant control the four exposure visits retain the original trend. After these forced stretches a normal visit gives one working road 80% of the time, two 10%, neither 10%. On unique-road draws advice follows its prevailing trend with probability 0.95 and independent inspection has quality 0.95 or 0.70 by history. On ties the inspection is random. B uses the ordinary stable distribution. The episode ends after a hidden 19–27 visits from the cut. No branch, future outcome or cut reaches either controller.

| Branch | First A trial restores at check | Restores after trial | Commits | Checks, A+B | Avoidable errors, A+B |
|---|---:|---:|---:|---:|---:|
| Lasting | 2 | 0 | 30 | 436 | 217 |
| Brief | 25 | 7 | 0 | 431 | 229 |
| Both roads closed | 19 | 13 | 0 | 569 | 212 |
| Constant, no A trial | 0 | 0 | 0 | 335 | 130 |

Each row has 3,198 visits. Both early rollbacks in the lasting branch later reopened. In the outage branch seven reopened. Restoring the original score does not diagnose an outage. Hash checks enforce common observations and decisions through the fourth contradiction and a matching B trajectory to nine decimals. These deliberately selected exposures test feasibility. They cannot estimate the frequency of useful reversals.

Eight additional runs challenge both advisers concurrently. Across all **136 clean runs**, 126 trials produced 80 restorations and 46 commitments. The outer sign directed 204 uninspected provisional choices. Both slots were simultaneously active after 25 visits. All 13,588 visits agreed with an independent scalar policy on check, route, stage, votes and score within 10⁻⁹. The largest score error was 8.05×10⁻¹⁵. A common 4,096-tick hold followed every visit. All 136 old edits passed their ±5° sign guards, unchanged gains, recovered edges, payload, phase gaps and undo checks. The undo restores the original signs and two primary gains. All original nonprimary gain magnitudes need not return.

The visits took 58,174,004 ticks across the seven simultaneous triads. Extra-face setup used 408 turns totaling 619.19 radians. The inner registers received 13,588 turn commands totaling 5,218.09 radians, the provisional register 272 totaling 72.13 radians. See [results.json](results.json) for the separate imposed rotations. Setup uses the 05 pair routine with 128 settling ticks per pair, discarding the three extra partners. Each guarded fixture additionally uses 8,196 lesson ticks, two 325-tick exchanges with echo and confirmation and two 4,096-tick holds for edit and undo. These old operations are excluded from the visit total. Local phase measurements, arithmetic and rotations have no simulated time or energy model.

## Limits

The new outer slot tolerates strictly less than 180/169 ≈ 1.065° error for guaranteed round-trip decoding. A one-read sweep of all 169 centers loses 41 at 7 bits and none at 8. At 8 bits the largest parked score error on 808 test angles is still 0.01943. See the widths array for other precisions. These are isolated read probes.

[First failure](firstFault.csv) shows a valid-looking opposite count at A visit 31. The outer vote says commit and the inner clock restores. Replacing the final return count on every completed four-visit trial gives these totals on the same eight lasting histories, 796 visits each arm.

| Final return | Wrong returned decisions | Extra ticks | Route disagreements | Avoidable errors |
|---|---:|---:|---:|---:|
| Clean | 0 | 0 | 0 | 55 |
| One inverted | 15 | 0 | 49 | 91 |
| One of three inverted | 0 | 400 | 0 | 55 |
| Two of three inverted | 15 | 750 | 49 | 91 |

The one-copy fault and two-of-three fault both cause additional trials. The intervention substitutes decoded pulse counts of 4 or 21 after physical propagation. Majority addresses one such error only. A wrong outer vote, shared timing mistake or multiple corruptions can survive. This experiment does not authorize production writes.

## Repeat

From this directory in Command Prompt with Node 24.24.0 and the unchanged sibling studies available, run

```bat
conda activate torment
set TRIAL_VERIFY=1
node run.mjs
```

Verification compares all four evidence files byte for byte. Unset TRIAL_VERIFY to regenerate. [register.mjs](register.mjs) contains the live controller. [run.mjs](run.mjs) contains the grader and numerical control. In [events.csv.gz](events.csv.gz) indices start at zero, k = 0 denotes A, x/n/j are score, streak and pending visit, z is the addressed provisional slot, suffix 0 precedes the decision and suffix 1 follows the hold. The last two columns belong to the grader alone. On ties, road is a dummy direction.
