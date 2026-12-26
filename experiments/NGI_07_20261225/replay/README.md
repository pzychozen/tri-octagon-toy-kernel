# NGI 07 · When the clocks can catch a mistake

**The map can check the outer bearing after a single edit.** Before any edit there are indistinguishable histories. Once a standard reversal has written an orientation into the map, the two encodings can be compared. No withdrawn directions or teacher labels enter these diagnostics.

## An orientation check already in the map

Let $m$ be the original outer local phase, $p=\arg(TX)$, and $d$ the cosine between $TX$ and $TY$. Initially $X$ points to 0° and $Y$ to −120°. A successful standard reversal negates $d$. An odd number of such reversals gives $d=1/2$ and exactly one primary gain negated relative to enrollment. With $p$ measured in the known map frame, the current gains are $\cos(m-p)$ and $\cos(m-p+60°)$.

For a Y reversal these equal the desired gains at $p=2m$. For an X reversal both targets are negated relative to that solution, so $p=2m+\pi$. The two nonparallel projections determine the angle. At even parity, $d=-1/2$ and $p$ is 0 or $\pi$, independent of $m$. Thus the map itself tells us when the check applies. It needs no edit index or counter.

At odd parity a new measured bearing $m'$ yields

$$
\widehat{\delta}=\tfrac14\operatorname{wrap}(4m'-2p).
$$

This recovers a differential outer slip of magnitude strictly below 45° if the map is trusted, the standard rule wrote it correctly and the fault occurred afterward. Estimate the original bearing as $\operatorname{wrap}(m'-\widehat{\delta})$. The result only identifies the bearing modulo 90°. A map error could produce a similar discrepancy. A faulty enrollment can pass the check.

[Post-write tests](redundancy.json) used 4,096 free ticks, then reversible probes on the live faces. Alarm thresholds were $10^{-8}$ radians or absolute log-ratio. The second test recomputes the expected length ratio from the current local angles, mapped gains, image cosine and known last policy. It checks against $\|TX\|/\|TY\|$. This assumes the same deterministic selector and reliable measurements. Many widths yield the same ratio, often 1.

| Fault | Phase alarms, uncapped | Ratio alarms, uncapped | Phase alarms, cap 9 and 5° guard | Ratio alarms, cap 9 and 5° guard |
|---|---:|---:|---:|---:|
| None | 0/512 | 0/512 | 0/434 | 0/434 |
| Both inner faces +113° | 0 | 0 | 0 | 0 |
| Outer local +1° | 512 | 172 | 434 | 170 |
| Inner local +1° | 0 | 162 | 0 | 116 |
| Outer local +90° | 0 | 256 | 0 | 266 |
| Outer local +1° after undo | 0 | 0 | 0 | 0 |

The +1° outer test reconstructed the pre-slip angle to within $8.89\times10^{-16}$ radians. This was an estimate only. No corrective actuator was applied based on the alarm. The table tests one standard write followed by a separate uncapped undo. The odd-parity derivation assumes error-free gain tracking between writes.

## What cannot be diagnosed from the two local readings alone

[Two explicit collisions](detect.json) use all-positive lessons, identity maps and a later arc described by center and half-width. Each starts with X and Y, then two rays at center ± (90° − half-width). After a differential disturbance on one face and another 4,096 free ticks, the slipped and clean cases agree within $1.56\times10^{-15}$ over 48 numbers, and $3.11\times10^{-15}$ over six measured powers. They encode identical ideal local angles. Both accept the same Y reversal under cap 9. In each slipped case the original policy would have declined before the fault.

| Slipped history | Indistinguishable clean history | Final X′ gains, slipped / clean |
|---|---|---|
| Center −60°, half-width 38.25°, inner local +1° | Center −60°, half-width 38.75° | −0.014816 / +0.001048 |
| Center −79.5°, half-width 60°, outer local +1° | Center −76.5°, half-width 60° | −0.055267 / +0.009756 |

The first case shows why a correct duration measurement alone cannot authenticate the width the sender meant to store. Within a fixed primary sector of half-width $h$, a bearing error moves the decoded center by $(1+k/h)$ times that error at fixed half-width $k$. Across a sector boundary, this local bound no longer applies. On the original bank the weakest initial sign margin was only 0.00793°. At the semicircle limit either sign of a π opening encodes the same width.

**Teaching errors.** Each of 512 original feasible histories received one wrong correction at each of four possible positions, one fault per run. An empty intersection rejected 512 cases at lesson three and 512 at lesson four. A conflict cannot identify which lesson was wrong. The other 1,024 produced exactly the same input and feedback sequence and final measurements as clean teaching of a different feasible answer. For example, group 0, mask 1, a wrong third bit teaches (−,+,+,−) instead of (−,+,+,+). Under unrestricted feasible labeling a detector that never accuses a clean history cannot flag these alternatives. The 50% split describes this enumeration. Independent teacher verification or extra redundancy would add information.

## Reviewed handoff

[Reference results](runs.json) reproduced 512/512 clean edits and undos on both the original and GPT bank. Guarded successes were 434 and 414. NGI 06's original guarded count was 438. GPT's new bank uses different seeds from the NGI 06 fresh bank. All 13 [old selector failures](old.txt) reproduced, with maximum aspect about 1.64 billion. The revised original maximum was 5,445.52 or less. The static wrong-width test harmed 12 and 82 accepted revisions. The guard applies only to the first write. The pilot's scorer and learner share a process, with grading kept outside teaching and planning.

Use Node 24.24.0 in Command Prompt in this folder. The driver checks normalized dependency hashes against the NGI 06 source manifest and checks the reviewed pilot hash before running the reference in read-only child processes. It extracts the relevant pilot functions into a module for the diagnostic scripts.

```cmd
conda activate torment
node reproduce.mjs
node detect.mjs
node redundancy.mjs
```

These local numerical experiments use the 042 free dynamics with clamped accumulators. They do not demonstrate physical transfer or modify the native kernel.
