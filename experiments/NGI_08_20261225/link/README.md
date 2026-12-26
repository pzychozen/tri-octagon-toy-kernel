# NGI 08 · How long does a trustworthy round trip take?

**A six-window echo can be wrong twice and still produce a positive acknowledgment.** In the [live example](echo.json) the inner clock sent 66. Starting three windows late made the outer clock hear 195. The same offset on the return leg restored 66. Both decodes passed the digit checks without correction. The inner clock then sent YES, approving the outer clock's wrong value. The two words have opposite orientation bits.

An explicit silent delimiter and a receiver that measures the separation of successive pulse centers solved the tested timing problems at a cost. The more conservative version listened for **480 updates per direction**, compared with 150 at a trusted start and known speed. An aligned one-window YES or NO cost another 25 updates. This gives 985 updates for the two long frames and the short answer. It assumes the short slot has a known start. A lost or faulty reply would need its own handling.

[Radio implementation](radio.mjs) · [Timing results](masks.csv) · [Failure examples](traces.json) · [Time and slew](cost.json) · [Echo alias table](echo-grid.json)

## The link

The original five scale settings 0.86, 0.89, 0.91, 0.93 and 0.95 produce 4–5, 8–9, 12–13, 16–17 and 21–22 ticks of contact per 25-tick sweep. Four base-five digits and two modular check digits give 625 possible messages. A single arbitrary count error is correctable when the other five counts are within one sample of their valid bands. All 97,500 replacements passed the independent count test. Two false counts can change the zero word to 381.

One face on each side uses the existing 042 spring-only equations via [NGI 07](../../NGI_07_20261225/gate/spring.mjs). Both other faces run freely. All four accumulators remain zero. Code on the transmitter sets the relative scale once per slot. The receiver sees the measured velocity residual only. No face state crosses the decoder interface. The same routine in the opposite direction gives the proposed return trip. This requires a route switch and the ability of the other side to control the gate's relative scale. Geometric contact alone does not supply either actuator.

The detector combines old position and velocity with the new local velocity and z. The default open threshold is $10^{-10}$ in the model's units. The instantaneous gate mask only drives the plant. The controller may read pulse centers and counts, the correction flag, and a self-estimated period or dispersion. In the post-count tests the error is induced **after** measuring the pulse centers, with no change to the physical samples. Losing a pulse physically is a separate experiment.

### From the handoff to broken clocks

Each condition in [the sweep](audit.mjs) used all 625 words on four continuing, settled starts. The raw period comparisons use two spin senses and sampling offsets 0.23 and 0.57. The period is the time to turn 60° measured in receiver updates. Drift changes that duration progressively. The actual mask is evaluated from the original gate supports.

| Raw, 150 updates | Correct | Rejected | Wrong word |
|---|---:|---:|---:|
| Clean or alternating ±1 plus one erased count | 2,500 | 0 | 0 |
| Blocked spring | 0 | 2,500 | 0 |
| Period −5% | 1,662 | 254 | 584 |
| Period −2%, −1%, +1%, +2% separately | 2,500 | 0 | 0 |
| Period +5% | 1,774 | 336 | 390 |
| Gradual drift from nominal to −5% or +5% | 2,500 | 0 | 0 |
| Unknown cyclic starting digit | 420 | 0 | 2,080 |
| One physically absent pulse | 2,500 | 0 | 0 |
| Independent uniform errors up to $2\times10^{-10}$ in measured residual | 0 | 1,576 | 924 |
| Same residual errors with threshold $10^{-8}$ | 2,500 | 0 | 0 |

At −5% and +5%, respectively, 30 and 24 wrong words passed the modular checks without any correction. Treating fewer or more than six pulses or a center displaced by over one tick as an alarm caught all 974 wrong period decodes but also flagged **every** correct ±5% decode. None of the 2,080 wrong cyclic decodes triggered that alarm. Timing regularity does not establish which slot starts a word.

## Resynchronization

**Known first slot.** The receiver listens for 159 updates, measures the six complete pulse centers, and infers period from their spacing. This handled all 2,500 examples of each ±5% mismatch by itself. With both −5% mismatch and alternating count errors plus an erased count, 1,907 passed, 584 were refused and nine were wrong. With 32 ticks per slot, 204 updates total, all 2,500 passed per sign. An absent physical pulse leads to refusal. This version assumes a known first slot.

**Unknown first slot.** The transmitter repeats six data pulses followed by one contact-free slot. This adds a sixth scale, 0.82, equivalent to the silent mask. The receiver listens for 15 nominal slots, identifies the approximately double interval between pulse centers and takes the following six pulses in order. At 25 ticks per slot, 375 updates total, −5% plus the count and erasure faults gave 2,245 correct, 255 refusals, no wrong words. At 32 ticks per slot, 480 updates, all 2,500 passed in each of the following tests.

- Either sign of 5% period error, a cyclic shift, alternating ±1 and one erased count.
- Either sign with 19 fractional starting phases cycled across the seven possible slot indices, including the delimiter.
- Gradual period change from −5% to +5%, or the reverse, plus the cyclic and count faults and uniform residual perturbations up to 0.0001 with threshold 0.0002.

Physically suppressing a data pulse in every repetition caused all 2,500 refusals on the fractional-start +5% test. This avoids guessing which pulse went missing. In all cases, observation noise is added to the measured residual, not injected into the underlying dynamics. These trials cover finite disturbances. A spurious edge, long outage or distorted pulse can defeat the detector.

### A conditional bound

For constant slot duration $P$ and a correctly isolated rectangular contact pulse of fractional duration $D_i$, integer sampling changes its length by at most one and its center by at most half a tick. The three-gap period estimate therefore has error at most $1/3$ tick, and the five-gap estimate at most $1/5$. Both estimates are formed from receiver data. With one further count error, the distance to the expected length at the measured period is at most $2+D_i/3$.

At $P\ge30.4$ the half-distance to any competing ideal length is at least $(30.4-1/3)\min_{j\ne i}|D_i-D_j|/2$. For the five numerically evaluated contact fractions, that lower bound exceeds the error bound by at least 0.01458 tick. See [the numerical check](cost.json). Under these premises nearest-duration decoding survives ±1 count in each correctly detected slot. The two modular checks can then repair one additional arbitrary count. This argument assumes correctly ordered pulse centers, no lost edge, resolved spring signal and a constant period. It does not certify general drift or the delimiter search.

## Echo is a second observation

The two clean codewords for 66 and 195 are (1,3,2,0,4,2) and (0,4,2,1,3,2). A three-slot rotation exchanges them. A distinct rule on the return leg can make this ambiguity visible. Send $E(y)=(106y+318)\bmod625$ for the heard word $y$, then compare the received return with $E(j)$ for the word originally sent. This is a public label convention and uses the same six slots. [The finite search](echo.mjs) chose the first affine permutation separating all tested rotation-only aliases, so the pure rotation results below are in-sample exhaustive checks.

| 625 words × 6 forward × 6 reverse offsets | Correct agreements | Wrong agreements | No agreement |
|---|---:|---:|---:|
| Literal echo | 672 | 3,148 | 18,680 |
| Distinct return convention | 643 | 0 | 21,857 |
| Distinct convention and +5% period error | 275 | 20 | 22,205 |
| Distinct convention and −5% period error | 304 | 23 | 22,173 |
| 32-tick delimiter mode, −5%, alternating ±1 and count 3 erased, either rule | 22,500 | 0 | 0 |

The [crossed table](echo-grid.mjs) combines measured one-way outcomes offline. The direct 66 and 195 example advances the actual four faces on both legs and through the response. Agreement is scored **before** the final acknowledgment. With both directions required to pass without modular correction, $E(j)=j+1\bmod625$ also eliminates pure cyclic wrong agreements. That requirement costs availability.

An explicit YES or NO uses the longest or shortest of the five contact scales in a 25-tick slot. Tests used 256 fractional sampler offsets per true bit, period −5%, 0% and +5%, with or without a +1 count fault and residual noise up to 0.0001 with threshold 0.0002. All 3,072 nonblocked replies were correct, and all 3,072 blocked replies were rejected. This test assumes known acknowledgment timing and direction. Substitution of an entire acknowledgment can still approve a wrong write. A round trip cannot validate the information originally stored in the sender.

## Equal time and equal angular speed

[Budget tests](budget.mjs) transmitted the same 256 messages on four live faces. A single sweep used the 07 scale function and spacing-three counts, with a linear rescaling and endpoint saturation for compressed sweeps. Each method received two corrupted trials per message. The single sweep used ±1 count. The six-window version used alternating ±1 and one erased count. Long six-window tests used the measured-duration decoder over one complete revolution with known start.

| Method | Updates | Speed relative to 07 | Clean out of 256 | Disturbed out of 512 |
|---|---:|---:|---:|---:|
| One sweep | 772 | 1 | 256 | 512 |
| Six windows | 4,632 | 1 | 256 | 512 |
| Six windows | 772 | 6 | 256 | 512 |
| One sweep compressed | 150 | 5.15 | 149 | 2 |
| Six windows | 150 | 30.88 | 256 | 512 |
| One sweep compressed | 25 | 30.88 | 26 | 2 |

At the 07 angular speed a full turn is six times as long. The 150-tick fast result requires 2.4° per update. The 480-tick synchronized version rotates at nominal 1.875° per update and spends 15 windows listening. A single count over 150 samples can have at most 151 values.

A [slew check](cost.json) covered all 36 ordered transitions including the 0.82 delimiter. Center a three-tick linear ramp at the closed boundary for the five data scales. Extend it on the delimiter side to limit the largest rate to 0.03 scale units per update. At periods 23.75, 30.4 and 32, all 97,524 sampled panel positions remained closed. The live code uses the corresponding ideal mask with a piecewise constant scale. No inertia, load, acceleration, cost of returning the scale actuator or loss of motor synchronization is included. Temporary data include the sender digits, current scale, sampler, count and local pulse times, old position and velocity. Caching only geometry coefficients accelerates repeated simulations.

## Reproduction

Run these commands here using Node 24.24.0, the sibling NGI 05 and NGI 07 directories and the local toy checkout. All five output files matched byte for byte on repeat.

~~~cmd
conda activate torment
node audit.mjs
node budget.mjs
node echo.mjs
node echo-grid.mjs
~~~

[Radio](radio.mjs) offers send and ack. The options for the plant specify period, drift, shift, phase, sensor noise and imposed count faults. Mode, threshold and nominal window length are receiver configuration. The implementation is isolated from the Lab and native kernel.
