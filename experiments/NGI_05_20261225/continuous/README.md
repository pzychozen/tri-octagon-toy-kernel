# One 042 clock, four cue lines

**A continuously running 042 pair learned additional signs without losing either old sign.** One new scalar kept track of how far the relative angle could move. On clean queries it answered both new cues in 256 of 1,024 episodes before the new lessons and 512 afterward. Every originally correct pair stayed correct. The 512 successes cover every assignment possible for this reader.

The cost is selective refusal. Four independently assigned cue responses exceed what one planar sign projection can express. The unguarded rule rejected 562 of 2,048 new lessons. A 5° safety margin protected weak responses better, with 456 complete episodes and 660 refusals. The experiment preserved old **signs**. Their analog gains changed.

**Recommendation.** Keep the guarded rule as a small, inspectable standalone NGI experiment if preserving prior sign decisions takes priority and refusing conflicts is acceptable. A four-slot store with explicit addresses solved every case. This experiment provides no advantage over it. The present rule cannot replace an old association with its opposite while also protecting its original sign.

## What changed

The [receiver](receiver.mjs) uses the existing 042 mirrored pair, three current panel powers, first-face rotation and independent free updates. Both accumulators stay at zero. The old and new signed inputs use the proposed Handoff 04 modulation. I added an online rule that uses **one scalar half-width** in addition to the physical face states. The half-width starts unset. A read uses only the current faces and the incoming signal. The scalar affects later learning, never the query itself. Removing the width at each subsequent update harmed retention.

Each sign lesson specifies a semicircle of relative angles that would have answered correctly. The receiver intersects that semicircle with the interval it already holds. If they overlap, it turns the first face to put the relative angle at the midpoint of the intersection and saves its half-width. If they conflict, it keeps the old state. The guarded version requires at least 5° of clearance on either side. Correct examples can narrow the interval too. This externally designed operation uses one correctness bit for the current signed signal. It gets no second target, initial bearing, cue address, stored example or other copy of the receiver. The 042 free equations have no such learning rule on their own.

## Matched results

Across 64 random preparations, each with all 16 sign combinations, one episode taught X and Y at the fixed 120° panel directions, waited 4,096 free steps, then taught X′ and Y′ at a common unknown rotation and waited another 4,096. Each cue was taught once. Queries used both signs at magnitudes larger than any training example. The 1,024 episodes share 64 preparation and noise draws. They are paired comparisons.

The middle column requires both old signs after their lessons, each new lesson and the final hold. The final column requires all four signs on the final read.

| Receiver | Old pair retained | New pair final | All four final |
|---|---:|---:|---:|
| Original 04 reflection | 339 | 857 | 348 |
| Frozen 05 stretch | 393 | 834 | 393 |
| Bounded shrink on error | 391 | 912 | 396 |
| Same shrink with reassigned flags | 339 | 878 | 350 |
| Same shrink on every lesson | 336 | 920 | 349 |
| **Interval with true feedback** | **1,024** | **512** | **512** |
| **Interval with 5° guard** | **1,024** | **456** | **456** |
| Interval with reassigned feedback | 241 | 261 | 63 |
| Interval treating every lesson as wrong | 256 | 256 | 64 |
| Interval with prior width discarded | 264 | 848 | 308 |
| Two named slots reused | 256 | 1,024 | 256 |
| Four named slots | 1,024 | 1,024 | 1,024 |

For the two true interval variants, a passive monitor also checked both old positive-direction signs at **every free update** beginning at the second lesson. Each variant gave 16,783,360 correct monitored readings. On the real clock, the weakest absolute normalized old gain rose from 0.000138 to 0.093742 with the guard. The largest old gain movement during adaptation was 0.85550 unguarded and 0.77228 guarded. The maximum observed old gain drift over the last hold was below \(1.3\times10^{-15}\) for both.

### Query noise

Each error column counts wrong answers out of 4,096, spanning both signs on the two cues. Training was clean. The matched input-direction errors were Gaussian with the given standard deviation. The new-cue columns include incompatible lessons that were refused.

| Noise | Old errors | New errors | Old errors, 5° guard | New errors, 5° guard |
|---|---:|---:|---:|---:|
| 0° | 0 | 1,124 | 0 | 1,320 |
| 1° | 16 | 1,160 | 0 | 1,320 |
| 3° | 36 | 1,184 | 0 | 1,322 |
| 5° | 66 | 1,218 | 18 | 1,334 |
| 10° | 134 | 1,292 | 74 | 1,392 |

The margin limits deterministic input error strictly below 5° on accepted clean constraints in the ideal geometry. Gaussian noise has unbounded tails. The zero observed old errors at 3° describe this test bank.

### Supporting files

[Equations, traces and reproduction](METHODS.md) · [Summary](results/summary.csv) · [All conditions and noise levels](results/noise.csv) · [Per-episode evidence](results/episodes.csv) · [Traces](results/traces.json) · [Matched inputs](results/design.json)

The [independent check](check.mjs) enumerates the angular cells with no Lab imports and verifies the observations. Reversing the lesson blocks in that geometric calculation swaps the protected pair. In the unguarded case, the original pair then passes 512 times and the rotated pair 1,024 times. The ordering gives priority. The balanced sign assignments themselves give neither pair an advantage.

These are numerical observations and elementary geometry in a separate study. No Lean theorem, app feature, production integration or change to the native recurrence is claimed.
