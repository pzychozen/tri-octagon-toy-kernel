# NGI 11 · How the tests work

[Findings](README.md) · [Interactive examples](Inspector.html) · [Initial design](plan.md) · [Handoff](NGI_11.md)

These are separate synthetic experiments. Each learner sees only the observations described in its protocol. The scorer can use hidden road conditions after the choice. Inspection costs 0.10. A mistake costs one unit on a street with exactly one working road. On a tie, either action has the same outcome, so dropping unavoidable failures makes no difference to paired comparisons. Unless stated otherwise, ± gives one standard error across independent preparations or paired differences. Counts of visits within a history do not measure independent replication.

## What the inspector angle estimates

Let D be the road chosen by default before an inspection. C is the inspected road. Both take values ±1. On a paid visit the traveler follows C and sees arrival Y in {0,1}. Set H = DC and Z = H(2Y−1). On a street with a unique working road G, the outcome gives 2Y−1 = CG, hence **Z = DG**. If the inspector is correct with probability q conditional on G, D and purchase, then E[H | G,D,paid] = (2q−1)DG on such streets.

On ties assume a fair random recommendation independent of the default and outcome. Both means then vanish on that subset. Suppose q is common over the observations and put m = E[1(unique) DG | paid]. The mean vector is

    (E[Z], E[H]) = m (1, 2q−1).

For nonzero m the line angle modulo π obeys tan φ = 2q−1. At m = 0 every q gives the zero vector. A small denominator makes the measured ratio unreliable. If quality changes within a window, the ratio weights each observation by the signed default advantage. Common recommendation bias on ties also invalidates the calculation.

The [pilot](pilot11.mjs) tracks a moving angle with each purchase,

    θ ← θ + (H cos θ − Z sin θ)/64.

For fixed conditional m the derivative of expected drift at atan(2q−1) is −m√(1+(2q−1)²)/64. When m is negative the stable direction switches by π. This local check gives no guarantee of convergence under changing selection and constant gain. The 30° cutoff implies q = (1 + 1/√3)/2 ≈ 0.788675 on the positive branch. Its value was chosen for the experiment.

The pilot tests |sin θ| ≥ 1/2 on ordinary invitations, sampling one in eight below threshold. It allows 10⁻¹² at the boundary. The seven-face replay waits 4,096 updates after purchases and one after skips. See [pilot output](pilot.txt), [source checks](source.json) and the [separate guarded experiment](guard/README.md) for the stronger timing and communication conditions. The [first B decision study](transfer/README.md) and [moving boundaries](shape/README.md) document their own spending controls, seeds, state and clocks.

## Why paid histories alone cannot price a check

In [the paired construction](price.mjs) the four probabilities for default only, alternative only, both and neither are (9,1,21,9)/40 or (19,11,3,7)/40. For q = 0.90, the four paid outcomes have the following masses in units of 1/800.

| Observation | Both worlds | Unique subset A | Unique subset B |
|---|---:|---:|---:|
| Agree and arrive | 372 | 162 | 342 |
| Agree and miss | 92 | 2 | 22 |
| Disagree and arrive | 228 | 18 | 198 |
| Disagree and miss | 108 | 18 | 38 |

Paid arrival probability is 0.75 in both worlds. The default succeeds with probability 0.75 or 0.55. Net check value is therefore −0.10 or +0.10. Each paired preparation uses the same random default, paid outcome and withholding draw in both worlds. The grader samples whether the observation came from a unique street using the corresponding column. Only the selected route and its outcome reach the learner.

In 512 pairs of 2,048 training visits, a random 10% of intended purchases were withheld before seeing the cue. For the following 2,048 fresh visits the rule pays if the training difference in arrival proportions exceeds 0.10. Across training each world spent 94,362.2 units on 943,622 checks. Withholding cost 2,373 missed arrivals and helped 2,421 times in A, compared with 26,100 missed and 5,044 helped in B. The estimated values and subsequent policy costs are in [totals](price.json) and [histories](price_histories.csv).

## Detecting shared change without labels

[Simulation](links.mjs) · [Detector](motion.mjs) · [Conditions](link_summary.csv) · [Paired records](link_histories.csv) · [Example traces](link_examples.json)

For each of 512 seeds and each sample size N, take 32 aligned windows of N paid checks per adviser. Normally each window draws q = 0.70 or 0.95 with equal probability. A default is right on 95% of unique streets. There are 10% ties of each type. Observations are sampled separately conditional on the schedules. Neither inspector names nor q reach the detector.

1. Compute atan(ΣH/ΣZ) in each window. Mark it missing if |mean Z| < 0.25. Require at least 24 valid readings on each side.
2. Difference consecutive readings, skipping gaps. Score the two lists by the dot product divided by both Euclidean norms on jointly valid entries. Compare lag zero and all 30 nonzero cyclic shifts of the second list. Each score requires at least 16 pairs and nonzero norms.
3. Accept a link only if lag zero beats all alternatives strictly and exceeds 0.45. These are design thresholds. The ranking is a diagnostic with no calibrated probability of shared identity.
4. Take N new observations from A alone. B already has x = 1/8 and zero surprises. Its invitation is held fixed. A valid link and a new signed A estimate below 30° suppress that invitation. All decisions are sealed before B's new outcome. Compare with unconditional purchase, skipping, pooling, omitting the lag test and a schedule-aware reference.

The newly tested B default succeeds on 70% of unique streets, with 20% ties. The conditional expected loss difference from skipping versus paying is 0.8(qB−0.70)−0.10. At N = 128, acquisition alone costs 8,320 checks or 832 units per preparation. The controller stores 64 readings and auxiliary arithmetic. Neither cost is included in the one-decision benefit.

Controls vary lag, quality, default advantage, traffic, biased tie cues and sudden separation. Distinct sources following exactly the same schedule use matched draws. The program asserts equality of both observed traces and the blind choice with the shared-source case. Sudden separation leaves all historical B readings unchanged. These controls isolate genuine limits on what prior measurements can establish.

## Continuous readings and timing

The [follow-up](sparse.mjs) uses two persistent moving angles in 256 paired preparations per condition. Each window has 16, 48 or 128 purchases per side, or 1, 4 or 16 sessions of 128 visits with ordinary NGI 10 invitations. Opinions restart per session. Calibration angles persist. An offset control moves both quality boundaries halfway through the window. A constant-storage score keeps two previous angles, a cross product sum and two sums of squares. It agrees with the zero-lag calculation but cannot reject an inferior lag. See [totals](sparse.csv) and [histories](sparse_histories.csv).

The [phase replay](phase.mjs) implements the first eight 48-purchase histories of each class with two angular stores and a reference. It retains the external detector and uses direct writes. Across 49,152 purchases with 4,096 free updates each, all 16 classifications agreed with the scalar calculation. Maximum angle discrepancy was 2.67 × 10⁻¹⁵ radians. [Replay data](phase.json) · [Per-history comparisons](phase.csv)

The [reproduction script](repeat.mjs) verifies this local evidence. The [33 / 37 / 666 analysis](counts/README.md) is independent of the learning experiments.
