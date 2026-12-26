# Six pin clocks · Tracking a return through the gaps

Three clocks index departures A, B and C. Three index expected arrivals A, B and C. Each clock needs room for more than its latest mark. The paired clocks reference the same launch record. This is a passive observer on 047 Exchange, with local reversals, origin and offset both 30°, scale 0.84, 12 ticks per turn and flight time 15. It has access to outbound history. The original geometry, motion and arrival reader remain unchanged.

For a launch at tick t, side s, letter j and signed turn b, mark source j and destination (j+b) mod 3, opposite side −s. At t+15, service the due mark before marking new launches. A missed arrival expires too. One launch per tick and a fixed delay make this assignment unique even without reading the contents or seed. An ordered circular buffer of 15 records would also suffice. No information travels to a remote clock unless it can observe the same marks or receives them separately.

## Route accounting

Across 128 preparations on seeds 15100–15227, all 178,587 departures reached their due tick. Z and the gate admitted 119,892 contacts and blocked 58,695. The standard 047 comparison with current state accepted 14,462. We checked both queue heads against the actual simulation on every tick.

| Record available at deadline | Correct due slots |
|---|---:|
| Last outbound mark on the applicable letter | 384 |
| Last expected inbound mark on that letter | 1,021 |
| Last marks survive on both | 272 |
| Both clocks keep all unresolved marks | 178,587 |

Even when given the correct letter to look up, a last mark is usually overwritten. With both banks restricted to one mark per letter, only one delivered contact retained both original marks. Peak concurrent counts were 9 on a single outbound letter, 14 on one inbound letter and 15 across all launches. Each side of the ledger counts the same packets.

A wrapped timestamp alone cannot distinguish ages 3 and 15 in a 12-tick turn. Among unresolved flights before the next launch, 177,399 deadlines had another mark with the same timestamp modulo 12. Requiring the same side, letter and direction still left 96,743 collisions. Modulo 16 left zero. Keeping order or a wrap bit resolves this ambiguity at the stated fixed flight time.

For a second ambiguity test, include unresolved flights whose predicted deadlines lie within one or two ticks of the current due instant. Assume prior deadlines have been serviced and the current tick has yet to launch. With ±1 tick, 163,221 due slots admitted another candidate, but zero after matching side, since eligible ends alternate here. At ±2 ticks, 70,498 slots retained another candidate even with side, letter and direction. These are potential ambiguities when selecting by a timestamp and route alone. They are not observed queue failures or jittered flight simulations.

## Payload check

Optional extra storage retains the six real components of the normalized complex launch triad for each unresolved packet. For an in-reach return y, compare it to that stored x. The ordinary 047 test instead compares y with the evolving receiver at arrival. We replayed alternate payloads at exactly the same slots.

| Incoming data | Squared overlap with x ≥ 0.99 | Squared overlap with x ≥ 1−10⁻¹⁰ |
|---|---:|---:|
| Unchanged genuine | 119,892 | 119,892 |
| Genuine rotated 90° in common phase | 119,892 | 119,892 |
| Identical contents from a different source | 119,892 | 119,892 |
| Neighbour at same launch tick (seed XOR 1) | 54,944 | 35 |
| One cyclic channel shift | 15,529 | 0 |
| Adjacent tick of the same run | 14,626 | 0 |

An even tighter test directly measured the minimum Euclidean distance after aligning one common phase. The closest neighbour was 1.7042 × 10⁻⁶ away. A distance cutoff of 10⁻¹⁰ accepted all unchanged, quarter-turned and copied packets and zero neighbours on these clean trajectories. This is a different tolerance from the squared-overlap test. We used no simulated content noise. The exact-copy control simply duplicates the normalized payload. A clock seeing identical timing, route and contents cannot infer that the source changed. The extra stored vector tests consistency with the launch, without establishing provenance.

## Replay

Run from this folder with SAMPLES set to the 047 binary recording directory containing 24, 3101 and 15100–15227. Seed 24 is a separate example. Its neighbour control uses 3101. The script imports the NGI 18 read-only wrapper for the 047 simulator.

~~~cmd
conda activate torment
node pins.mjs "%SAMPLES%"
~~~

Append --write to regenerate [summary](summary.csv), [per-seed results](by-seed.csv) and the [first 240 ticks of seed 24](seed24.csv). In the trace ±1 denotes upper/lower or signed spin, zero denotes absent. A, B and C use indices 0, 1 and 2. Negative letter or launch tick indicates no event. Arrival side and letter give the intended destination even if blocked. Outbound and inbound queue lengths are after each tick.
