# When should the clock pause a remembered preference?

**Pausing a lesson helped when demand changed slowly.** In the hidden switch and return test it gained 685 correct signs in 345,600 requests. A change every 60 requests made the same rule worse than uniform timing. One additional bit from observed contact detected a hidden label swap that the request counts alone missed. Unequal measurement noise could reverse which motion delivered more correct signs even with exactly the same contact schedule.

The controller keeps the avoided opening in two registers on the seven occupied triads. A disagreement fails the run. The choice to serve uniformly for one block never clears either register. All motion changes happen at the seam between complete turns. No sign labels or success feedback reach the controller.

[Measurements](summary.csv) · [First history by block](first.csv) · [All paired histories](histories.csv.gz) · [Registration and writes](teachers.csv) · [Count arithmetic](grid.csv)

## The threshold after discretization

Let \(k\) denote the avoided route. The continuous shares at fixed strength 0.75 are

\[
  d_k=d_0-L,\qquad d_{j\ne k}=d_0+L/2,\qquad
  d_0=W/(2\pi),\qquad L=0.75\sin(W/2)/\pi.
\]

Therefore the expected contact gain over uniform timing is \(L(1-3p_k)/2\). Its zero at one third assumes a stationary request mix independent of angular position. It predicts time in contact. It does not prescribe an optimum for decoded signs. I checked all 5,673 assignments of a chosen label and three nonnegative request counts summing to 60. Maximum discrepancy from summing the three shares directly was \(1.18\times10^{-16}\).

**A turn of 360 ticks slightly changes that breakpoint.** The [actual midpoint schedules](grid.csv) allocate 50 slots per route under uniform motion. The avoided route gets 14 slots and the others get 68 and 69 under the stored preference. Let \(p=p_k\) and let \(r\) be the fraction of all other requests that need the 69-slot route. The expected slot difference per turn is

\[
  (18+r)(1-p)-36p.
\]

The zero ranges from \(18/54=1/3\) through \(19/55\approx34.55\%\). Both 30- and 60-request decisions still agree with the continuous rule on their entire count grids. For example, 20 of 60 requests weakly favors keeping the preference and 21 of 60 always favors pausing. That alignment can disappear for other block lengths. These are expected contacts for a fixed mix over time. A particular packet can miss every open tick.

## Live test

[Occupied preparation and audit](guard.mjs) · [Unreset stream](experiment.mjs) · [Paired scoring](run.mjs)

Each of the 192 learned [NGI 13 teachers](../../NGI_13_20261226/teachers.csv) is paired with a different valid [guarded edit fixture](../../NGI_13_20261226/guard/README.md). The preparation relearns the four protected signs, completes the original 325-tick radio edit, then waits 4,096 ticks. Two adviser registers hold the original test scores and streaks, and the inspector starts at 27° or 32°. The second outer triad B receives the [NGI 09 six-window introduction](../../NGI_09_20261225/six/six.mjs) and 360-tick teaching record via the actual spring. The public frame boundaries and the installed registration are supplied. All twelve starting configurations occur sixteen times each. The [receiver](../../NGI_13_20261226/orientation/receiver.mjs) identifies the ordered shortest opening from B’s spring residuals. A minimum separated from the next count by at most 14 ticks would be rejected.

A common phase rotation of both outer triads and the inspector stores that minimum while preserving its within-sector offset. The first outer counter is shifted in multiples of four so its difference from B modulo three carries the same label. This uses two degrees of freedom for one lesson. The storage test assumes read and write access to both counters and a registered absolute phase axis. After 4,096 disconnected ticks, each paired arm starts from an identical copy of those seven cells. All seven continue evolving for every one of the next 21,600 ticks. There is one independent live payload sender and no resets between signs. All explicit accumulators remain clamped to zero. The environment generates fresh traffic independently of the teacher’s previous reward samples.

At the start of each 12-tick packet the scheduler rereads the two labels. A controller counts the reported requests for the avoided label. At the next seam it uses uniform motion for one block if that count exceeded a third of the preceding block. It starts with the remembered preference and keeps counting while paused. A 60-request block spans two turns and a 30-request block spans one. Both need a public turn boundary, a temporary count and a pause flag. The 60-request version also needs the parity of the current turn. This switch is an explicit policy.

The signal is an independent ±1% scale change. Only the selected physical route can energize the Research 042 spring. The decoder uses local noisy position and velocity, exact local drive, known packet boundaries, impulse templates, accumulated scores for two possible sender parities and a fallback coin. The decoder has no access to the packet label, sign, hidden schedule or teacher. These follow [the NGI 13 joined reader](../../NGI_13_20261226/relay.mjs). Unlike that test, motion starts at the fixed seam to avoid jumping in angle when switching schedules. All five policies share the same signs, requests, coins and standard-normal samples within a history. Different regimes reuse these draws for matched stresses. Each arm has 345,600 packets.

### What the schedules can see

* **steady** requests come in the teacher’s original 50/45/5 proportions. **change** exchanges the last two probabilities after 8–12 blocks, with the original assignment restored after 18–22 blocks. A block here is 60 requests. The two change times are sampled independently on that grid and hidden from the controller.
* **bursts** has the same change points but repeats the previous requested category with probability 0.9, otherwise redrawing. The first packet and each change start fresh. **alternate** exchanges the probabilities every 60 requests. **neutral** uses equal shares for all routes.
* **rewire** supplies the original request labels throughout while switching the physical mapping at exactly the same times and on the same traffic as **change**. **glitch** instead swaps the two labels downstream with independent probability 0.02 per packet. The latter has no persistent regime change.
* **unequal** changes just the measurement noise in steady service. **q25** uses 40/35/25. **q45** keeps the secondary and avoided routes exchanged for the whole trial. The noise rules are given below.

**Contact check** adds a one-bit mismatch flag to the 60-request policy. If the decoder finds a nonempty spring pulse, compare its measured ticks with the scheduler’s own slot chart. Require one clear slot for the whole pulse. When either the observed slot or the reported request is the remembered label, set the flag for disagreement and clear it for agreement. The flag forces uniform timing at the next turn seam, in addition to the ordinary count test. Without a clear contact, its previous value persists. The check needs a common time origin, known slot chart and a path for the decoder’s existing mask estimate to reach the controller. It never reads the hidden physical route. It can suspend a misleading preference without learning a replacement.

### Reading the measurements

All differences below are percentage points. Approximate paired 95% intervals use the standard error of 192 history-level differences times 1.96. Each regime reuses the same teacher bank. These are exploratory comparisons without a multiple-comparison correction. Pauses are measured against the ideal contact decision of the **underlying demand regime**, even during bursts. A true sign optimum could be different. The summary counts paused and stale packets in the denominators of their own regimes. A false pause includes the initial lag after the old regime returns. The first lag counts packets until the first appropriate motion after a change. A zero lag means that motion was already active. A blank lag with all misses means the controller never entered that motion. A first switch does not guarantee that the controller stayed there.

| Demand or routing | Uniform | Fixed preference | Count 60 | Count 30 | Count 60 + contact |
|---|---:|---:|---:|---:|---:|
| steady | 58.115% | 60.166% | 60.166% | 60.166% | 60.166% |
| change | 58.116% | 59.189% | 59.387% | 59.398% | 59.387% |
| bursts | 58.058% | 59.173% | 59.261% | 59.314% | 59.261% |
| rewire | 58.116% | 59.189% | 59.189% | 59.189% | 59.302% |
| glitch | 58.124% | 60.106% | 60.106% | 60.106% | 59.912% |
| alternate | 58.079% | 58.729% | 57.818% | 58.429% | 57.818% |
| neutral | 58.080% | 58.089% | 58.114% | 58.125% | 58.114% |

* **Hidden demand change.** Counting 60 added 685 correct signs over keeping the preference, or +0.198 points (paired interval +0.144 to +0.253). The controller paused after 62.2 requests on average and resumed after 55.6. It still used the stale preference for 13.00% of the changed regime and paused on 4.66% of the old and returned regimes. Counting 30 shortened those lags to 34.4 and 25.3, with more stale service at 17.25%. No pause or resumption was missed.
* **Correlated bursts.** The 60-request policy’s gain fell to +0.087 points (+0.029 to +0.146). Stale service reached 42.75% and false pauses 6.31%. The first pause lag increased to 99.7 requests. Both count policies eventually entered the appropriate motion in every changed and returned segment.
* **Hidden rewiring.** The 60-request count missed every switch. Contact feedback spotted all 192 and paused after 38.75 requests on average. It left 6.40% stale service, gained 392 correct signs over fixed motion (+0.113 points, +0.049 to +0.178) and resumed in 190 of 192 returns. The average wait for those resumptions was 123 requests. The restored opening is rarely requested, so evidence for clearing the flag can arrive slowly. The cost appeared under the 2% intermittent glitches. Contact feedback paused 9.18% of all requests and lost 672 correct signs relative to fixed motion (−0.194 points, −0.238 to −0.151).
* **Alternating demand.** The latest 60-request block predicted the opposite of what came next. Counting 60 lost 0.911 points relative to fixed motion (−0.980 to −0.842) and 0.261 relative to uniform (−0.335 to −0.187). The shorter window reduced the penalty without removing it. At equal demand the 60-request contrast against fixed motion was +0.026 points (−0.034 to +0.085).

### Unequal sensors can reverse the delivery result in either direction

Both position and velocity readouts use independent Gaussian perturbations with standard deviation 10⁻⁹ in the clean runs. In each stress the noisy route or routes instead have standard deviation 10⁻⁵. Packet endpoints reuse the same underlying standard-normal sample with the noise scale of the packet being decoded. This is a deliberately strong stress. It affects observation alone. The controller and decoder receive no sensor quality metadata. A higher noise floor also perturbs the decoder’s accumulated sender-parity estimate.

| Avoided share | Higher noise on | Contact gain of fixed over uniform | Sign gain of fixed over uniform | Paired 95% interval for sign gain |
|---|---|---:|---:|---:|
| 5% | None | +4.347 | +2.052 | +1.948 to +2.155 |
| 5% | Other two | +4.347 | −0.045 | −0.156 to +0.066 |
| 25% | None | +1.365 | +0.605 | +0.504 to +0.705 |
| 25% | Other two | +1.365 | **−0.706** | −0.835 to −0.576 |
| 45% | None | −1.589 | −0.786 | −0.889 to −0.684 |
| 45% | Avoided route | −1.589 | **+1.359** | +1.041 to +1.676 |

At 5%, the noisy contrast was inconclusive. I added the 25% and 45% comparisons to test both directions. At 25%, the clock spent extra time favoring noisy routes and lost 0.706 points. At 45%, uniform timing gave more contact, but favoring the two quieter routes delivered 1.359 additional points. Here the 60-request switch reduced accuracy by 1.222 points relative to holding the preference. Under identical traffic with clean observations, the switch gained 0.735 points instead. The contact histories within each clean and noisy pair for a given policy coincide. No change in request counts alone could tell those cases apart.

## Protection and clock budget

Each history includes 1,800 packets and 30 protected checkpoints. Across 192 preparations × 12 regimes × 5 policies there were **11,520 streams and 345,600 successful checkpoints**. All four edited signs and their ±5° tests held. The minimum guard margin was 5.0108°. The edited map and encoded width word were unchanged at every checkpoint. Maximum absolute gain drift was below 9 × 10⁻¹⁶. The two protected gaps, recovered interval endpoints and three auxiliary angles differed by less than 6 × 10⁻¹⁵ radians. Every run retained the avoided label after the rollout and after an additional 325-tick NGI 08 undo transaction and 4,096 free ticks. The NGI 13 rollback check restored all four old signs and both primary gains, with maximum gain error below 1.7 × 10⁻¹⁵. The NGI 13 undo criteria cover the earlier responses and two primary strengths. They leave restoration of the entire pre-edit map and secondary strengths untested here. Absolute phase, raw signed product and full counter position remain consumed or perturbed by the storage operation. All packet masks matched the physical spring contacts, even where sign decoding was poor.

Every schedule uses 30 requests per turn and 12 ticks per request. The elapsed-time scores assume parallel cell evolution and cost-free local reads, writes and control decisions. All controls pay the same matched setup, even uniform timing. No claim is made about the cost of independently building an always-uniform device.

| Budget per history | Ticks | Ordinary fixed service, correct signs per 1,000 ticks |
|---|---:|---:|
| Deployment alone | 21,600 | 50.138 |
| NGI 13 matched startup plus deployment | 39,540 | 27.390 |
| Including guarded preparation in parallel, column per1000 | 43,261 | 25.034 |
| Also charging the post-test undo, column withUndo | 47,682 | 22.713 |

The archived teacher is charged 3,500 preparation + 384 settling + 8,640 training ticks. The prior guard costs 3,500 preparation + 128 settling + 8,196 training + 325 exchange + 4,096 retention ticks. I use the longer of the two setup paths, then add 960 for registration, 360 for teaching and 4,096 for the fresh hold. Already prepared auxiliary faces and the independent sender can be staged in parallel. These are scheduled costs of preparing the fixtures. Actual code loads archived teacher coefficients and reuses initialization tables. One-time template construction, instrumentation and machine compute are excluded. Raw correct counts include lucky guesses. A chance-only reader expects 900 correct out of 1,800, or 20.804 per 1,000 guarded ticks.

## Replay

From this directory in a Conda-enabled Command Prompt, run

```cmd
conda activate torment
node run.mjs
```

The default command recomputes the evidence, compares text after normalizing line endings and decompresses the historical rows for comparison. Set TRAFFIC14_WRITE=1 only to regenerate this directory’s evidence. Five worker threads split histories. The reproduction uses the unchanged sibling NGI 05–13 sources and historical toy checkout. These observations concern the isolated Research 042 spring with the added controller. The native kernel is outside the experiment.
