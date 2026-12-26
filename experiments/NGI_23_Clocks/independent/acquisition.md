# Can the silent lower clock find a contact?

**Yes, in 123 of 128 initially blocked pairs.** The lower gate alternated between its two timing positions every 12 ticks until its first raw contact, then held. Median first contact was tick 19 among those reached. Of the 123, 122 received another contact at least 15 ticks later. Only 66 pairs heard something in both directions. A first contact is a weak measure of lasting communication.

| Starting gates | Timing rule | Lower reached | Inactive | First tick, median | Reached again ≥15 ticks later | Lower contacts |
|---|---|---:|---:|---:|---:|---:|
| Upper shifted one tick | Fixed | 0 | 128 | — | 0 | 0 |
| Upper shifted one tick | Lower alternates until heard, 12 | 123 | 5 | 19 | 122 | 34,708 |
| Upper shifted one tick | Lower keeps alternating, 12 | 123 | 5 | 19 | 122 | 17,215 |
| Upper shifted one tick | Both step once, 12 | 119 | 9 | 19 | 0 | 194 |
| Upper shifted one tick | Both alternate until heard, 12 | 125 | 3 | 19 | 14 | 2,781 |
| Upper shifted one tick | Both keep alternating, 24 | 128 | 0 | 27 | 127 | 19,014 |
| Aligned | Fixed | 61 | 67 | 296 | 60 | 30,909 |
| Aligned | Lower steps once, 12 | 0 | 128 | — | 0 | 0 |
| Aligned | Lower alternates until heard, 12 | 61 | 67 | 312 | 60 | 30,884 |
| Aligned | Both keep alternating, 24 | 128 | 0 | 47 | 128 | 11,839 |

**Silence is ambiguous.** Before tick 15 no arrival is possible. A single adjustment at tick 12 can destroy a working schedule. With the upper gate shifted, the five lower seeds 35119, 35192, 35203, 35204 and 35206 never had a valid lower Z on any odd tick. Every upper departure in that fixed schedule arrives on an odd tick. Those five cannot be rescued by moving the lower gate alone.

**Old flights can create a false impression of alignment.** With both sides initially opening on even ticks, moving both once at tick 12 leaves them both opening on odd ticks. All 194 lower contacts came from flights already in transit. Repeated blind switching every 24 ticks reached all 128 lower ends in both starts and 127 pairs in both directions in each start. These ongoing switches deliberately exploit transients. Their cost and lower contact counts matter when choosing between broad access and throughput.

## Test boundary

This added controller uses elapsed local ticks, its own gate setting and a latched local contact bit. The two-sided controllers act separately. No verdict, bearing, remote state, seed or expected arrival reaches the decision rule. The gate alone shifts. The same 128 separate native trajectory pairs run for 5,000 ticks without rate drift, observation loss or signal corruption. They share the same tick grid and 15-tick flight. We replay the actual door masks, local Z eligibility, 82° reach, post-meeting pole reversal and routed destination. The fixed aligned arm checks first and total lower arrivals against the original simulator per pair. The study scores geometric encounters. Message recovery remains a separate task.

Run `node acquisition.mjs "%SAMPLES%"` after [preparing the recordings](README.md). Add `--write` to regenerate [all 48 conditions](acquisition.csv) and [6,144 pair records](acquisition_pairs.csv). Start 0 means aligned and 1 means the upper gate starts one tick ahead. Pre shifts once before tick 0. Once and Repeat adjust after a silent interval of w ticks and stop upon local contact. Blind keeps adjusting. The interval is 12, 24 or 48 ticks. First and last use −1 for absent contacts. Medians omit inactive preparations.
