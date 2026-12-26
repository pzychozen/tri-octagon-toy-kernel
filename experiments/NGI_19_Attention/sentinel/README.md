# NGI 19 · Can the inner clock wake the outer clock?

Yes, in an observer with an added one-bit alarm. The outer clock can catch later packets without reading the trigger. **The cost advantage depends on which clock pays for a check.** Matched direct reading kept the trigger and caught every later packet available to the split design.

## One concrete burst

Seed 8166 has four passing returns at ticks 162, 174, 186 and 198. With empty backgrounds, lower slot 3 sees 162, wakes the outer clock at 163 and catches 174 and 186. The outer clock sleeps again before 198. That final packet triggers another alarm. The other five fixed lower slots miss all four. Cycling through lower slots across turns catches 186 and wakes at 187 for 198. Every upper schedule misses this lower burst.

## Test

- The NGI 18 observer computes eligibility from the 047 gate, recorded Z, angular reach, the 15-tick flight and frozen side-only rule 3. All departures, meetings and signs continue. A shutter can skip contents but cannot create a contact. For 30° origin and period 12, the lower end opens at residues 0, 2, 4, 6, 8 and 10. Upper windows are one tick later. The end is a choice of monitoring location, independent of which clock reads it.
- While asleep, assign one window per turn. Compare each fixed choice with cycling through the six by turn index. Charge one poll even if no route reaches the window. Only an eligible packet incurs a content check, including checks of empty carriers. A passing relative overlap of at least 0.99 schedules a wake for ticks t+1 through t+24. While awake, check every eligible packet on either end. No extension, replay or same-tick handoff. The observation horizon truncates the last bout.
- The inner reader is **assumed** to have access to the same eligible comparison as the outer reader. The noiseless alarm, shutters and timer are added mechanisms. No independent inner dynamics or physical signal propagation is established. Both direct controls use the same scheduled windows. Periodic reads the trigger only. Direct with bout performs exactly the split design's checks on the outer clock, including the trigger.
- Seeds 8110–8237 yield 98 calendars with 64 reachable arrivals. Of the first 6,272 arrivals, 6,002 are upper and 270 lower. Sweep four consecutive genuine contacts starting at indices 8–55 among the first 64. The remaining contacts carry either empty signatures or the neighbouring seed's payload from the same launch tick (seed XOR 1). Grading uses source labels, scheduling sees only timing and current paid verdicts. Each background has 4,704 overlapping episodes with 2,685 useful bursts and 10,149 passing genuine packets. The 30 short calendars are excluded. These counts describe this cohort and timing only.

## Results

Upper cycling illustrates the tradeoff on the more populated side. This comparison is exploratory. Detection requires a genuine outer acceptance. Mean delays from burst onset condition on successful detection.

| Empty background | Inner checks | Outer checks | Commands | Bursts found | Missed useful | Genuine packets at outer | Mean delay |
|---|---:|---:|---:|---:|---:|---:|---:|
| Periodic direct | 0 | 46,944 | 0 | 1,547 | 1,138 | 1,578 | 6.42 |
| Inner alarm | 46,332 | 9,611 | 1,547 | 1,150 | 1,535 | 2,250 | 8.58 |
| Direct with bout | 0 | 55,943 | 0 | 1,547 | 1,138 | 3,797 | 6.42 |

The alarm woke after 7.42 ticks on average for the 1,547 genuine triggers. In 397 cases no later passing packet reached the outer listener. In 1,042 useful bursts neither clock checked inside the burst. Lower cycling detected only 81 useful bursts after 111 genuine triggers.

A unit charge per check and remote command totals 57,490 for the split design versus 46,944 and 55,943 for the direct controls. Price the monitoring time separately. The split design adds 109,113 sleeping polls and 36,582 awake ticks, identical to direct with bout. Periodic uses 111,168 polls. The CSV keeps those costs separate. These are counts, without measured energy or wall time.

Pure empty controls triggered no alarm. With only neighbouring-seed packets, upper cycling woke on all 98 calendars with 349 false alarms. In mixed foreign traffic 15,679 of 16,776 alarms were false. The outer clock found 1,927 useful bursts and falsely accepted 89,233 foreign packets. The apparent improvement in burst coverage includes accidental listening caused by false alarms. A high relative overlap is insufficient to prove source identity.

## Reproduce

Use Command Prompt with `conda activate torment`. From this folder run `node check.mjs "%SAMPLES%"` with SAMPLES pointing to the directory of generated binary traces from the parent experiment. Use `--write` to regenerate CSVs. The sibling NGI 18 observer and original Lab are read-only dependencies. No native dynamics change.

The fixed rows sum the six separate choices. Divide by six for phase averages. Cycling rows use one schedule. The two delay columns sum ticks over trueWakeRuns and detected respectively. A false wake means a passing background packet triggered a bout. A genuine trigger can still produce an unproductive bout. The cost column excludes optional time prices. The single-seed table records waking instants and genuine outer matches.
