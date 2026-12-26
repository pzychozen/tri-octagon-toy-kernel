# How much can any same-gap choice gain?

This is a hindsight bound on one frozen 5,000-sample Torus Return replay. The source is the bundled seed 24 run, exchange mode, delay 15, spin −1, Z_vec, independent gates offset by 30°, unchanged payload and the relative reader at 0.99. Both poles start positive. The gap mask and the Z readout fix every departure. No policy may skip a launch or retroactively change a flight. Each same-gap meeting allows either keeping the pole or reversing it before the new departure.

| Origin | Pole rule | Never | Always | Flip on acceptance | Flip on rejection | Minimum | Maximum | Maximum contacts |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 0° | Meeting end | 70 | 70 | 70 | 70 | 70 | 70 | 96 |
| 0° | Both together | 70 | 0 | 42 | 0 | 0 | 70 | 96 |
| 30° | Meeting end | 231 | 215 | 215 | 231 | 147 | **281** | 2,106 |
| 30° | Both together | 231 | 175 | 182 | 230 | 105 | 258 | 2,083 |

Counts through Maximum are accepted packets. Maximum contacts separately optimizes reached packets regardless of verdict. At 30°, the local acceptance-only rule reaches 2,036 packets while accepting 215. Never flipping reaches just 1,160 and accepts 231. A witness for 281 acceptances reaches 1,210, taking 54 flips. The witness releases its control after the last possible acceptance. It does not minimize flips.

## Why the ceiling is exact for this trace

A state stores the two current pole bits and the last 15 departing direction bits. Missing launches are fixed by time. The oldest launch supplies the arrival bearing. Its reach, verdict and same-gap status are computed before branching. Each legal action updates the poles, shifts the queue and appends the outgoing sign. No motion or state depends on earlier history beyond these bits and the fixed trace.

The backward recursion maximizes immediate reward plus successor value over both legal choices when a meeting occurs, and only the compulsory choice otherwise. A negative unit reward gives the minimum. It runs the entire horizon. A separate forward calculation merges identical future states, drops queue bits that cannot affect the future meeting or reach, and records the winning flip times. Acceptance can stop after sample 475 at 0° or 712 at 30° because neither direction can be accepted later. The two methods agree. A final replay checks the witness using explicit prior departures. Always and never also match the Lab simulator.

The relaxed bound lets each launch choose either sign freely. At 30° the local optimum reaches all 281 individually possible acceptances. The joint-pole optimum falls short. At 0° the local flips leave the count unchanged across all reachable choices. The stored counts of legal and optimal decision histories refer only to the forward prefix ending at the last possible acceptance, including decisions on that tick. Many histories can end in the same state.

This search knows the future. A causal learner receives no such information. Acceptance tests similarity under the existing rule and does not establish source identity. The counts are exact for the sampled Boolean outcomes evaluated with the Lab's floating-point conventions.

[Algorithm](ceiling.mjs) · [Witnesses and counts](ceiling.json). Run `node ceiling.mjs --check` in this directory using Node 24.
