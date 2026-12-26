# NGI 18 · What does a rejected encounter leave behind?

The 047 observer remembers the **parity of same-gap meetings on each side**. One rejected meeting can change a later route. For a fixed arrival and departure geometry, the pole signs carry no information about the payload or its verdict.

## Matched replay

The two saved seed 24 series used here are identical, so they supply one trajectory. With the default 047 exchange rule, the upper A packet launched at tick 4 meets a lower C departure at tick 19. Both initial signs are positive. The observer flips the local pole before scoring the packet. The score cutoff is 0.99.

| Tick 19 intervention | Score | Verdict | Lower sign after hold | Probe from lower C |
|---|---:|---|---:|---|
| Remove the tick 4 launch | — | No arrival | + | Upper B |
| Original | 0.474532 | Rejected | − | Upper A |
| Cyclic channel shift | 0.280409 | Rejected | − | Upper A |
| Packet with empty payload | — | Unknown | − | Upper A |
| Substitute tick 13 geometry | 0.994104 | Accepted | − | Upper A |
| Send to a different gap | — | Blocked | + | Upper B |
| Disable flips, original packet | 0.474532 | Rejected | + | Upper B |

The tick 13 substitution is a retrospective positive control. The wrong-gap case is a synthetic intervention on the arriving packet. All other tick 19 cases were also checked against the actual 047 observer.

Only the two signs crossed into the 4,096 idle updates. The experiment cleared all flights, suppressed new launches and excluded logs from the readout. An external lower C probe at the final gate pose read the sign through the destination. The recorded Z by itself produced **no spontaneous departure** there. With zero spin both signs routed to upper C.

## Limits

For side h, the rule gives p_h(t) = p_h(0) × (−1)^(number of meetings on h). After the first three rejected meetings at ticks 19, 31 and 43, separate holds yielded upper A, B and A. Two meetings cancel. If the starting sign is unknown and equally likely to be positive or negative, one meeting and no meeting give identical sign and route distributions. Absolute encounter detection needs a known initial sign or a matched comparison.

All 71 meetings in this trajectory were lower-side events, with 54 accepted and 17 rejected. Removing the incoming packet at each meeting reversed the matched probe result. Shifting every payload or emptying every payload preserved the full flip and destination sequences. The replay checked five settings across 5,000 samples each. Persistence follows from the observer's explicit flip rule and quiet hold. It does not establish spontaneous retention in the native kernel, resistance to noise, or erasure of other records outside the two signs.

## Reproduce

In Command Prompt from this folder, run `conda activate torment` and then `node check.mjs`. The check compares against `results.csv`. Use `node check.mjs --write` to regenerate it. The script reads the 047 observer and saved Lab runs without changing them.
