# NGI 13 · Methods and controls

[Results](README.md) · [Interactive replay](Relay.html) · [Initial plan](plan.md) · [Handoff](NGI_13.md)

## Replication and evidence boundaries

I checked the handoff’s five source digests, extracted its pilot and ran it against the local checkout and prior offline viewers. [Pilot code](pilot13.mjs) · [Full console record](pilot.txt)

* All 512 NGI 12 preparations and their cyclic copies reproduced the measured teaching result. The pilot read 922,320 spring decisions with zero disagreements, and checked 2,766,960 individual eligibility values. These are repeated deterministic calculations. Its expected sign accuracies come from a Gaussian integral on separately reset packets.
* Immediate coefficient error before clipping averaged 0.008888 on 360 slots. The 512 timing-only schedules gave 24.0121% teacher contact on the target. The copied contact averaged 23.9700% across 1,536 orientations. A one-sector label cycle gave 9.0522%. The first-tick-only spring and pure common-phase payload controls had zero separation in the tested shell readings.
* The handoff’s 0.06938 coefficient error for using the timing inverse on the matched resizing study is the error from observed tick counts. The intermediate 0.06870 printed by the pilot compares continuous intervals. Teaching in this study always holds the clearance factor fixed at 0.885, with geometric shrinkage retained.

The new experiments have separate roles. The [registered observer and packet study](study.mjs) tests learning and timing information. The [orientation study](orientation/README.md) tests registration. The [registered stream](stream/README.md) runs a separate continuous payload pair using the learned schedule. The [joined test](relay.mjs) keeps B itself from the start of teaching through delivery. The [guard audit](guard/README.md) tests interference with seven earlier triads on independent fixtures. Results from these distinct settings are labeled separately.

## Timing, contact and training

The [NGI 12 geometry](../NGI_12_20261226/methods.md) has a fixed outer frame and an inner copy at scale 0.885 times the largest size fitting all three outer panel half-spaces. For the pair Oᵢ to I1, every third site k must satisfy (Oᵢ−k)·(I1−k) > 10⁻¹¹. The 37 sites and their 666 possible pairs come from the Research 043 mesh plus the marked center. [Common code](common.mjs) independently bisects the edges of the three measured windows. Their width W is 50.26681357° and their centers ψᵢ are approximately 75.87851°, 195.87851°, 315.87851° for i in [3,10,0].

Write e(x) = (cos x, sin x). In radians the time density and time within a turn are

    p(x) = [1 + w·e(x)]/(2π)
    T(x) = [x + u sin x + v(1−cos x)]/(2π),  w = (u,v).

The norm of w is at most 0.75. The receiver needs both the window order and the known angular calibration. At continuous resolution it can recover

    dᵢ = W/(2π) + S w·e(ψᵢ),   S = sin(W/2)/π
    w = 2 Σ dᵢ e(ψᵢ) / (3S).

All three fractions sum to 0.4188901131 regardless of w. Summing the ticks before decoding discards the direction. The reference teaches through one spring enabled on the union of the disjoint windows. In a payload stream one externally requested route gates that spring. This mapping from a geometric comparison to availability is new.

The [primary bank](teachers.csv) has 32 independent draws per favorite and handedness. The 192 histories were shuffled, using a new random mounting offset per history. Fresh demand splits and independent streams use another 192 histories. The balanced worlds are 50/45/5 and their reflections, with 52/36/12 on the holdout. Each training run begins at uniform movement. A sampled shaft phase x has density p(x). Its physical angle is x plus the mount. The learner observes x and the binary result on the requested route. The environment selects that route and evaluates the reward. The learner has no shares, other outcome, ideal vector or switch marker.

[Training](teachers.mjs) · [Sign reward and calibration](packets.mjs) · [All frozen copies](frozen.csv)

| Mode | Feedback | Training exposure |
|---|---|---:|
| contact | Eligibility, with 5% chance to flip the result | 24 × 24 visits |
| direct | Correct sign after a 12-tick impulse, NGI 12 update | 24 × 24 |
| centered | Same success bit with chance baseline 0.5 | 24 × 24 |
| short | First harmonic of signed success at uniform speed | 24 × 24 |
| long | Same uniform-speed estimate with more visits | 240 × 24 |

Contact and direct modes add the batch mean of (Y−0.05)e(x)/(1+w·e(x)) to w, then project to the disk. Centering substitutes 0.5 for 0.05. The fixed-speed estimates sum (Y−0.5)e(x) and choose a vector of length 0.75 in that direction if nonzero. The centered and fixed-speed variants are exploratory. The longer estimate wins exposure at a cost. These packets are separate draws on a circular schedule with fresh prepared states. Nominal training elapsed time is 360 ticks per turn, assuming parallel or cached training probes. It excludes rebuilding each freshly prepared trial in series. The primary contact-trained joined run has no training packet resets because only geometric eligibility is being rewarded.

## Receiving, holding and decoding

The [Research 042 equations](../../notebook/TriOcta_Lab/web/portal-math.js) and [spring implementation](../../notebook/TriOcta_Lab/web/portal-gate-math.js) run with gain off and both explicit accumulators held at zero. Let h* = log((1+√5)/2). The locally available teaching residual is

    r = v_next − 0.8v − 0.05 z_next + 0.30(h − h*).

A pulse is heard when |r| > 10⁻⁸. The registered capture uses the pre-update records from the Lab writer, shifts them forward by one and appends the final state for the last observation. I caught and corrected an initial one-tick alignment mistake before generating the bank. The observed run lengths divided by 360 enter the inverse, with projection to the disk. A receiver exactly at h* can be insensitive to an open spring.

For a measured vector of radius r and angle φ, write two additional copies of B at phase offsets φ ± acos(r/0.75). After waiting, read the two relative phase vectors, sum them and multiply by 0.375. The writer, absolute timing convention and reference cell are explicit. During disconnection all three cells advance separately with no teacher or bit rewards. Free phase equivariance explains the clean result. It does not protect against arbitrary perturbations. [Protected signs, margins and undo](guard/README.md)

The [NGI 09 introduction](orientation/README.md) is a deliberately encoded timing signal read by residuals, using six complete openings in a 960-tick listening interval. A known start of the next 360-tick teaching record and a fixed physical register between the two geometries are required. The learner sees the ordered local counts and gate observations. The orientation is scored only afterward. In the joined run each of the twelve discrete starting configurations occurs sixteen times. The receiver keeps its own reference and stores. A new independent amplitude sender enters after the wait. The two added rhythm triads continue evolving while the same B receives. At every new turn the actuator uses a fresh reading of the two relative angles. The teacher and old reward stream are absent. All choices are advanced on separate copies of the same post-wait state for paired comparisons.

## From movements to fresh signs

Each sign multiplies all three sender amplitudes by 1 ± 0.01. The receiver observes its local h and v with independent Gaussian errors of standard deviation 10⁻⁹. The model’s internal evolution is noiseless unless a separate perturbation is indicated. Signs are independent fair draws. A completely closed packet carries no bit in this interface and scores at chance.

**Isolated packets.** For each learned history use 4,096 fresh test packets and the same route, launch, sign, counter pair and noise across all policies. The fixed decision rule compares noisy final h and v with two pre-calibrated always-open endpoints at the known counters. The simulator caches signed endpoints for identical masks and counters. The 384 cached combinations still have independent noise and sign draws. The decoder never sees a scheduling mask. The [per-history records](packets.csv) and [score table](policies.csv) report the following comparisons for contact training.

| Timing source | Demand-weighted contact | Sign accuracy |
|---|---:|---:|
| Uniform | 13.963% | 53.893% |
| Longest measured pulse | 16.205% | 54.646% |
| True most requested route | 16.498% | 54.798% |
| Held copy | 18.040% | 55.295% |
| Immediate copy or scalar registers | 18.040% | 55.295% |
| Teacher | 18.050% | 55.295% |
| One-sector slip | 12.006% | 53.180% |
| Shuffled donor with same favorite | 15.492% | 54.446% |
| Opposite secondary preference | 12.602% | 53.436% |
| Known-demand contact optimum | 18.295% | 55.428% |
| Steer away from shortest | 18.272% | 55.436% |

The shuffled donor is a random derangement by cyclic shift within each favorite. The opposite donor always exchanges the two secondary demands. The contact optimum maximizes continuous open time. The discrete packet classifier rewards full frames and can order near-equal schedules differently. A numerical tie between scalar and angular storage was tested for each held evaluation, including identical decoded totals by route.

**Registered continuous stream.** Use a fresh payload pair once and then advance it through 1,200 launches without resetting either state. [Detailed assumptions and controls](stream/README.md) · [Errors by role and physical route](stream/routes.csv) · [Equal service, counter slip, overlap and noise](stream/summary.csv). The trajectory decoder uses 12 measurements after the initial reading and knows the local drive z. Changing this readout to the pilot endpoint control reduced the copy to 51.49%. The one-tick sender counter error in this version reduced it to 50.22%.

**Joined live stream.** The same B used to receive the teaching burst stays live. An additional receiver-side calculation deals with the new sender’s unknown starting counter. For the specific settled preparations, counter residues c and c+2 have equal spring proximity trajectories for either isolated sign. This follows from the alternating sign of h−h* after two counter steps in the periodic drive, followed by squaring in the proximity function. The four precomputed traces agreed pairwise in the test. The receiver needs only **parity**, with packet starts supplied every 12 ticks. This calibration problem is distinct from the six-sector registration.

For each packet the receiver compares hypotheses for both signs under each of the two counter classes. The velocity residual estimates the force mask, using whichever of zero and −0.10(h−h*) is closer. The decoder simulates two candidate local h,v paths per class using that mask, the measured initial state, exact local drive and fixed single-impulse proximity templates. It accumulates the smaller squared path error across the two signs for each class and selects the current sign at the class with lower accumulated error. Empty masks are scored with an independent coin. No true labels, requested route, teacher vector or future tick reaches the sign decoder. The class accumulators are additional numerical state. No gate masks were misread in the clean joined study and the final class matched for 192/192 held copies. The blocked control provided no class evidence. [Per-history relay](relay.csv) · [Summary](relay_summary.csv) · [Setup](relay_meta.json)

**Stale schedules.** The external request guard compares the sum of the stored schedule’s continuous dwell advantages over uniform on the previous 60 requests against zero, then chooses copy or uniform for the next block. It can reactivate. The sign classifier never receives those route labels. This extra input is essential for this particular guard. On independent reassignment, each history retains the same favorite and draws the secondary ordering independently. Across 1,200 packets the copy gave 58.64%, the guard 58.93% and uniform 57.91%. Opposing assignments gave 57.27%, 57.90% and 57.96% respectively. [Detailed contrasts](relay_summary.csv)

## Uncertainty, costs and replay

For paired outcomes the sampling unit is the independently trained history. Each comparison subtracts two scores on the same tape first. Intervals for the joined and isolated studies use the mean ±1.96 sample standard errors across 192 histories. The registered continuous study uses 1.972. These are descriptive simulation intervals. Multiple comparisons were explored. The twelve orientation variants are not independent samples.

The joined budget is 3,500 preparation ticks plus 384 settling ticks, 8,640 training ticks, 960 introductory ticks, 360 teaching ticks, 4,096 free ticks and 14,400 payload ticks. Total 32,340 ticks per history under parallel cell updates. This budget excludes source-file loading, one-time template construction and decoder operations. It measures elapsed ticks, not energy or compute. Scores per tick count lucky guesses. For the joined copy, subtracting 50% chance gives about 3.71 excess correct signs per 1,000 ticks. The measured comparison is conditional on matched budgets and the deliberately strong sensors.

Run in a Conda-enabled Windows Command Prompt in this study directory with the sibling studies and local toy repository present.

~~~cmd
conda activate torment
node verify.mjs
node browser.mjs
~~~

The [verifier](verify.mjs) checks source digests, reproduces the supplied pilot, regenerates the teacher bank in memory and compares the experimental data and standalone HTML with the saved evidence. The optional [browser test](browser.mjs) uses an isolated temporary Firefox profile and port 49784. It checks both layouts, controls, motion and all 2,304 measured coefficient reconstructions. The [viewer](Relay.html) itself opens offline. Its two animations use calculated timing profiles on the actual mesh and replay a common aligned turn for comparison. The payload summary always uses the recorded joined runs. [Viewer source](relay.tpl) · [Build](build.mjs)
