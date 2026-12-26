# The 37-point clock · methods and limits

[Findings](README.md) · [Viewer](ThirtySeven.html) · [Initial design](plan.md) · [Timing and probe design](timing-plan.md)

## Source and new assumptions

The [Research 043 mesh](../../notebook/043_Monster_Cube/geometry.json) supplies 18 coordinates vᵢ, face order and normals. The [source fingerprint and derived groups](nearest.json) record the identity of the data. In the observer, outer IDs run from 0 to 17, inner IDs from 18 to 35 and center is 36. Pair Oᵢ ↔ Iⱼ has cross-pair index k = 18i+j. Only the [diameter table](diameter/pairs.csv) uses global site IDs for both endpoints. Each seam group consists of the two shared endpoints plus their one-step panel neighbors. The three groups cycle under +120°.

[The original Lab check](historical/README.md) uses the existing arc observer. In the independent shell model, working in the outer frame removes common rotation. Put outer positions at vᵢ and inner positions at sR(θ)vⱼ. The scale s = b L(θ) with L = 1/[2 cos(θ mod 120° − 60°)] comes from the exact three panel supports. For b below one the inner shell has positive panel-normal clearance. Maximum angular speed, acceleration and work are separate questions. [Finite panel calculations](clearance/README.md)

At b = 0.84 the new geometry comparisons are made over one full relative turn. A cube, native phase evolution, gate state, receiver or ground truth from BV19 plays no role in choosing a pair.

## Two eligibility rules

For reciprocal nearest partners use each side's full set of 18 opposite-shell alternatives. All original radii satisfy R² = 1/12 + 1/4 + ((√2−1)/2)². Thus

    |vᵢ − sR(θ)vⱼ|² = (1+s²)R² − 2s vᵢ · R(θ)vⱼ.

For s > 0 this preserves all rankings and ties as s changes. A pair wins if its dot product is maximal in both row and column. [The enumerator](windows.mjs) solves all 34 comparisons per pair using roots of A cos θ + B sin θ + C, then tests between consecutive roots and checks the endpoints. Floating-point root merging uses 10⁻⁸ degrees. The viewer includes tied choices within 10⁻¹² in squared distances at unit width. Exact ties contribute zero duration. There are 18 distinct switching angles. [All intervals](windows.csv) · [Boundary counts](boundary.csv)

The criterion for ever opening is equality of the two unscaled z coordinates. The four height sets have sizes 3, 6, 6 and 3. Therefore 3² + 6² + 6² + 3² = 90 pairs have an interval of positive width. The [analytic derivation](clearance/README.md) gives the three possible widths. Columns start and end wrap modulo 360°. A zero span means no opening.

For the second test, require (p−k)·(q−k) > 0 for every other site k. Boundary points count as blockers. The [independent diameter study](diameter/README.md) enumerates all 666 pairs over the three baseline turns by isolating roots. It also derives why swapping a seam tip and a rim vertex across shells can change eligibility. For both rules, the observer keeps material IDs as the shell turns. A label-following sensor and an observer that continually relabels sites by position would answer different questions.

## Phase-conditional prediction

[Forecast code](forecast.mjs) · [Scores](forecast.csv) · [Probe errors](probes.csv) · [One-length ambiguity](ambiguity.json)

Fit empirical frequencies for the nearest rule on 720 poses at clearance factor 0.84. Pose i starts at (i+0.37)/2 degrees. Evaluate at +(i+0.19)/2 at 0.78 and −(i+0.83)/2 at 0.99. Forecast 10° ahead in the known direction. These are angular steps, independent of the later clock training. The frequency tables use the predicted 10° angle bin, the different-group indicator, or signed offset (outer group − inner group) mod 3, optionally including original height match. The mixed control independently permutes the two balanced lists once. It is illustrative. For all 324 candidates at each pose, Brier loss is mean (prediction−actual)². Skill is one minus loss divided by baseline loss. There are 466,560 decisions, including 21,240 positive ones. Repeated geometry and rotational copies are correlated. The exercise is a deterministic test of information loss, with no population significance claim.

The direct probe reads squared lengths A, B, C from I0 to O0, O3 and O10 in that order. The outer tips have azimuths 120° apart, identical horizontal radii and equal height. The squared lengths have the form K − M cos(θ−2πj/3) with a common M > 0. Hence

    B + C − 2A = 3M cos θ
    √3(C − B)  = 3M sin θ
    θ = atan2(√3(C − B), B + C − 2A).

Common scaling cancels. The test varies outer width by 0.93 + 0.06 sin(2θ). Noise is independent uniform additive error in each length before squaring, in original width units. The clean and noisy probes use the computed angle and exact window table, then score against fresh three-dimensional nearest calculations. At noise ±0.001 the whole next set matched in 1,431/1,440 poses. At ±0.01 that fell to 1,378. The bearing is observable from a snapshot, while the signed future advance is supplied. A single length O0–I0 cannot distinguish +110° from −110°.

## Timing feedback

[Training code](learn.mjs) · [Timing law](timing.mjs) · [All preparations](learning.csv) · [Learning curves](learning_trace.csv) · [Individual targets](all_targets.csv)

Shaft phase x and physical angle θ differ by a fixed random mounting angle for each preparation. One revolution has unit duration. Use a time density p(x) and cumulative time T(x),

    p(x) = (1 + u cos x + v sin x)/(2π)
    T(x) = (x + u sin x + v(1−cos x))/(2π).

Project w = (u,v) to length at most 0.75. Speed relative to uniform ranges from 1/1.75 to 4. The display inverts T by bisection. It renders the physical form of w by rotating the two coefficients through the mounting angle. All analytic time integrals use radians.

For each of 24 turns sample 24 independent uniform-in-time visits by rejection sampling from p. At each visit return one noisy bit Y with probability 0.95 if the hidden requested pair is available and 0.05 otherwise. With e(x) = (cos x, sin x), update at a turn boundary by

    w ← project[ w + mean( (Y − 0.05) e(x) / (1 + w·e(x)) ) ].

The expected increment before projection is the gradient of expected reward with respect to w. The known baseline reduces noise. The learner stores two real coefficients plus temporary sums and needs access to measured phase. The reward source supplies the task. No classifier tells the learner which angle or endpoint to favor. This is an added numerical controller with a geometric actuator. It was not a latent degree of freedom in the original triad. Abrupt changes between turns are allowed.

For one opening of width W centered on phase ψ, its time fraction is

    W/(2π) + sin(W/2)(u cos ψ + v sin ψ)/π.

The best permitted direction points at ψ. Any three copies spaced 120° apart have zero sum of first harmonics. Therefore the learned term cancels across each triplet, preserving the aggregate time of the nearest graph. A single clock cannot separately ration co-occurring windows, even when the material labels differ.

All 512 preparations start from zero. Each target receives 576 training visits and 128 fresh evaluation visits per preparation. The O3 ↔ I0 experiment yielded 24,892 noisy successes out of 65,536 fresh arrivals versus 16,111 under uniform timing. Reassigning the same amplitudes to random directions gave 16,013. Phase-independent training gave 16,093. For an inaccessible pair, any success bits are false positives. Target changes start with the prior learned coefficients. The additional sweep tests 128 new preparations per accessible target. Reported uncertainties are standard errors across simulated preparations using deterministic pseudorandom streams. The trials illustrate model behavior, without hardware or empirical validation.

## Moving the boundaries

[Resize experiment](resize.mjs) · [Results](resize_summary.csv) · [Full records](resize.csv)

This exploratory follow-up uses actual empty-ball feedback for O3 ↔ I1 at b₀ = 0.885. Train timing as above. Let w be the learned two-vector in physical angle coordinates. Apply it also to the clearance factor through a separate actuator b = b₀ + 0.14 w·e(θ). The adjustment is bounded by 0.105. Reverse the sign for the negative control. All these routes use the same learned vector for a given preparation. Resizing was not trained independently. The other two pairs are O10 ↔ I1 and O0 ↔ I1. Exchanging the roles to O1 ↔ I3 leaves the pair blocked.

Because L repeats every 120°, the integrals against first and second harmonics vanish. With both speed and size active, mean width in time equals mean(L) × (b₀ + 0.07 |w|²). The initial combined test increased mean width by 4.4076%. The subsequent matched control uses

    f = 1/(1 + |w|/2)
    b = b₀ + 0.14 f (w·e(θ) − |w|²/2).

This preserves the time average and stays in [0.78, 0.99]. The equal-width share was 24.965% with a standard error of 0.014 percentage points. Each trial bisects the endpoints of the observed window, integrates the timing law, and checks the interval and mean-width calculation on a 3° grid, refined to 0.1° for the first twelve preparations. The controls match revolution duration and mean size. They do not match torque, peak acceleration, power, or a strict energy budget.

## Six openings in the original Lab

[Sixfold study](six.mjs) · [Results](six_summary.csv) · [Preparations](six.csv)

This is separate from relative shell motion. The existing analytic arc intervals are compared with the Lab's finite-panel detector at 3,600 poses per scale. For 192 uniform visits choose the largest magnitude of Σ(Y−0.05) exp(ikx) among k = 1,…,9. The pilot supplies an explicit frequency dictionary and spends extra working storage. Then train for another 384 visits at that frequency using the same projected update with e(kx). Separately force k = 1 or k = 6. The evaluator uses the original six identical intervals. A first harmonic cannot change their summed duration. Of these nine frequencies only the sixth can. If the uniform fraction is q, the largest possible fraction in the bounded family is q + 0.75 sin(πq)/π. Fixed-period Lab easing has different speed constraints. No receiver beliefs or native variables are changed.

## Verification

Keep the sibling toy repository in place. From this directory in a Conda-enabled Command Prompt, run

~~~cmd
conda activate torment
node verify.mjs
node browser.mjs
~~~

The [verifier](verify.mjs) recalculates the studies and compares the stored files, including the standalone viewer, without updating them. [The optional browser check](browser.mjs) uses an isolated temporary Firefox profile on Windows and port 49783. The viewer itself opens offline and requires no server. [Viewer source](clock.tpl) · [Shared geometry](geometry.mjs) · [Build script](build.mjs)
