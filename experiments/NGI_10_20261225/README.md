# NGI 10 · Doubt without forgetting

[Open the two clocks](Doubt.html) · [Methods and negative results](methods.md) · [Original handoff](NGI_10.md) · [Reproduction](#reproduce)

**The clocks can use a learned rule to decide when to check. The inner clock can also protect an opinion while the outer clock tries the opposite.** The first ability saved checks. The second reduced the damage of automatically reversing a good opinion. Simply updating gradually still made fewer mistakes after a brief disturbance.

These are local simulations of a proposed controller. The native kernel, accepted reference, NGI 09 experiment, Lab and public checkout are unchanged. No training of Ryuki or other deployed system occurred.

## Watch visits 27 through 30

In [one measured seven-triad trial](trial/paired.csv), both receivers hold **+0.953636** after reconstructing A’s earlier opinion. At visit 27 both pay for a check, oppose A and arrive on time. They have exactly the same evidence. In one world either road would have worked. Only the experimenter knows this.

| A visit, zero-based | Lasting reversal | Restored after four |
|---|---|---|
| 27, check | On time | On time |
| 28–30, try the opposite | Three arrivals | Three misses |
| Final inner score at 30 | −0.953636 | +0.953636 |

For those three visits the inner clock transmits the **same word 624**, which carries no sign. The outer clock reads its provisional direction from its own geometry. The last return bit grants or declines the reversal. The three misses on the right are the price of this particular trial.

The [live trial study](trial/README.md) adds **one seventh triad on the outer clock** for provisional directions and vote counts. The original six keep their roles. Across 136 clean runs and 13,588 visits, the two controllers agreed on every invitation, choice and state within tolerance. The old guarded edits and all 136 undos passed. The first forced trial committed in 30/32 lasting branches, 0/32 restored branches and 0/32 road closures. These are engineered exposures. The much larger hidden-switch test below is a separate measure of usefulness.

## The check rule became three regions on a dial

I gave a numerical learner past **randomized** choices to check or skip. It saw the arrival on the chosen road only. It compared the two on-time rates for similar combinations of opinion strength and recent surprises. At a price of 0.10, the paid check needed to improve the estimated arrival probability by over ten percentage points.

With a 95% accurate inspector the learned rule chose the following registered inner-face angles. Angles grow counterclockwise from the local reference. The displayed endpoints are rounded.

| Previous surprises | Region for buying a check |
|---:|---|
| 0 | 40.013°–49.987° |
| 1 | None |
| 2 | 209.347°–240.653° |
| 3 | 299.347°–330.653° |

[The angular implementation](sectors.mjs) used those six endpoints alone for the invitation. It reproduced **all 24,576 learned-policy visits** in the [six-triad relay](angle/README.md), including every message, choice and recorded state. The score, opinion update, addressing and return signal still use their usual operations. The controller needs the signed panel angle. A magnitude alone loses the quadrant.

The four quadrants, score bins, price and update law were design choices. The randomized data selected which regions to use. No seventh triad was needed for this check rule. The regions are an implementation of the learned comparison inside this simulation. They do not establish that native geometry spontaneously discovered a policy. [Angular verification and endpoint precision](sectors.json)

## What did it buy?

The primary study has 1,024 fresh matched histories in each of four worlds. Each row covers 277,674 decisions by both advisers, with an unknown horizon, unrestricted checks and a 95% accurate inspector. One avoidable failure costs 1, a check costs 0.10. The baseline uses ordinary updating with checks at uncertainty or after at least two surprises. The cost difference is learned minus baseline, per history, with paired standard error.

| World | Baseline checks | Learned checks | Baseline errors | Learned errors | Δ cost ± SE |
|---|---:|---:|---:|---:|---:|
| Lasting reversal | 28,954 | 17,170 | 12,814 | 13,125 | −0.847 ± 0.037 |
| Restored after four | 28,862 | 16,992 | 12,776 | 13,143 | −0.801 ± 0.038 |
| Eight visits with both roads closed | 35,854 | 22,400 | 12,473 | 12,904 | −0.893 ± 0.039 |
| No change | 21,316 | 12,012 | 11,036 | 11,187 | −0.761 ± 0.032 |

Across the four matched worlds that is **46,412 fewer checks and 1,260 additional errors**. Total deployment cost went from 60,597.6 to 57,216.4, a 5.58% reduction. A user who values mistakes more heavily can prefer a more cautious policy. The 277,821 paid training checks and 27,180 training mistakes are separate costs. The deployment comparison does not recover that expense over this test set.

**Learning while paying for exploration was harder.** In fresh streams the online learner started empty. In its fourth block, before inspection accuracy fell, it still cost 1.15 more per history than the two-surprise rule. In the final block it cost 0.91 more. It learned a useful distinction relative to a policy paying for the same probes before the shift, but the precomputed table had a substantial head start. [Online experiment](online.csv) · [Check-only feedback test](checks.csv)

## Should the outer clock change its mind?

These are avoidable errors on A in the **12 visits immediately following the four-visit disruption**, over 12,288 opportunities per branch. Each branch had the same opening four contradictions. The learner never saw the cut, world or unchosen road.

| Policy | Restored | Lasting |
|---|---:|---:|
| Reverse immediately on the fourth surprise | 1,433 | **519** |
| Park the old opinion and try the opposite | 794 | 690 |
| Keep updating gradually, check after two | **502** | 542 |
| Learned checks with gradual updating | 631 | 616 |
| Learned checks plus provisional trial | 914 | 700 |

The reversible trial prevented **639** errors compared with an automatic reversal after restoration. It incurred **292 more** than the gradual two-surprise policy. With stochastic reversals in place of the four forced contradictions, restoration errors were 677 for the trial, 1,053 for automatic reversal and 499 for gradual updating. A trial can protect the stored sign and still make costly choices while trying the opposite.

I would keep the gradual update as the baseline, retain the angular inspection rule as a cost-sensitive option and keep the provisional writer experimental. There is no evidence of an advantage over a matched scalar implementation.

## Why a fourth surprise cannot settle the matter

The [independent audit](audit/README.md) reproduced all 114,688 archived policy rows, including the supplied 32,768 decisions. Four consecutive surprises leave at most 353/2048 ≈ 0.17236 confidence under the ordinary update. That excludes a fifth under clean local readings and both tested spring quantizers. Dropped writes and sufficiently large phase errors can break this bound.

The original 33/34 wrong directions became **585/650** on a fresh lasting-reversal bank. In 425 paired histories with the fourth surprise exactly on the last shared disturbed visit, retaining the old sign was wrong on the next visit in 425/425 lasting reversals and 0/425 restorations. This is a grader-selected subset. Its value is the identical observable prefix.

**A check that succeeds can still have been unnecessary. A state that survives can still be used incorrectly.** A 180° reference slip preserved the stored scores but changed 26 invitations and two routes. One bad final reply also caused an incorrect rollback. Both failures, and the limits of the proposed safeguards, are recorded in [methods](methods.md).

## Reproduce

Keep this directory beside the existing NGI 05–09 studies and the local toy checkout. In a Conda-enabled Command Prompt in this folder, with Node 24.24.0 available, run

~~~cmd
conda activate torment
node repeat.mjs
~~~

The verifier checks the original input digests and the [frozen design](design.sha256), replays the handoff and three substudies, regenerates 12 outputs in a fresh temporary folder and compares them against this evidence. The viewer works offline with no server. The numerical scripts use only Node built-ins and the project’s local modules.

[Plan](plan.md) · [Pilot output](pilot.txt) · [Study totals](results.csv) · [Paired differences](paired.csv) · [Per-history file](histories.csv.gz) · [First failures](failures.json) · [Audit](audit/README.md) · [Six-triad relay](angle/README.md) · [Seven-triad trial](trial/README.md)
