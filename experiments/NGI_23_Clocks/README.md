# NGI 23 · What survives a silent turn?

[Open the offline replay](After_silence.html) · [Pilot replication](pilot/README.md) · [Independent clocks](independent/README.md) · [Finding contact](independent/acquisition.md) · [Deciding when to read](decision/README.md)

**The three pin clocks can compare orientations across a missing revolution if the earlier directed mark is still present.** The two-boundary test and later route evidence together identified the parity of the hidden lower pole reversals in **121 of 125** eligible original gaps. With separately seeded oscillators the result was **29 of 57**. A different way of advancing the same memory handled longer silences. The lower clock also identified some upper departure pins under clock drift, even when the upper phase stayed ambiguous.

Everything here is an isolated 047 Exchange experiment. NGI 22 and its proofs are published in [80ba94c](https://github.com/pzychozen/tri-octagon-toy-kernel/commit/80ba94c73712574b846d0ab847dd61b430cce5c2). The NGI 23 results are numerical. They leave the Lab, native kernel and reference files unchanged. No NGI 23 result is claimed as Lean-verified.

## Start with seed 15133

In the replay the upper observer is blind. The lower side sees A → B at tick 2494 and again at 2508. Both launches wound the same way, yet the second visible contact reversed the pole. Something must have reversed it an odd number of times in between. The geometry answers at tick 2508 from scheduled marks, or at 2510 from the moving path. The route-only observer still cannot answer at tick 2552. Reveal the grader to see five hidden reversals. The reader cannot give that count or the five times.

Switch to **Separate seeds** and look at 35100. The 12-tick outage is bounded by visible readings 20 ticks apart. The old mark has expired. **Keep last contact** recovers an even result under a revised storage rule. Then open **Independent clocks** to compare arrival coverage, complete return paths and selective reading.

## 1 · Reading the orientation

The [NGI 20 dials](../NGI_20_Mirrors/tracking/dials.mjs) record a launch pin j and its scheduled destination k in two banks of three 15-bit masks. An NGI 22 lower receiver originally had neither launch bank. Here the observer gets local outgoing geometry only at surviving lower contacts. Hidden contacts make no marks. This changes access and the write filter. It uses no additional oscillator. We test alternatives separately.

With Exchange defaults, j and k are adjacent modulo three. Write their unit vectors as uⱼ and uₖ. The orientation is

**h = sign det(uⱼ, uₖ) = sign sin(120° × (k − j)) = −p**,

where p is the local pole *after* the contact. We only need to compare directions. A common rotation preserves the determinant. A consistent reflection reverses both signs and preserves the comparison. An exit pin alone allows both windings, so no function of two exit letters alone can supply this invariant for arbitrary routes.

For consecutive surviving contacts r and e let cₑ be the instantaneous flip at e. The parity of reversals strictly inside the gap is

**F mod 2 = [hᵣ ≠ hₑ] XOR cₑ.**

The final XOR removes the visible endpoint flip. An odd answer proves at least one reversal. An even answer allows none. In the unrestricted routing model two adjacent hidden flip choices can both be toggled without changing this parity. That argument concerns the observer's possible histories. It does not prove that every such history occurs under the native recurrence.

### What the memory buys

* **Two scheduled marks.** The model knows the destination at launch. These are directed route labels, with no assurance of arrival. The reader compares before overwriting the oldest slot. A missing 12-tick revolution spans six lower opportunities, so the nearest visible timestamps are at least 14 ticks apart. At 16 ticks the old mark is gone.
* **Observe the path.** The existing drawing law keeps the first sample radial. At age two the projected angle has moved by 120° × (2/15 − 0.1) / 0.8 = 5° in the winding direction. The cross product of the position rays at ages one and two reads this sign. Store one lit pin for the positive turn or its two-pin complement for the negative. Three bits distinguish six directed choices and silence. This recodes one 45-bit bank. The local readout needs two successive samples of the same flight. A 5° differential angle error can erase the sign. This geometry is generated from the simulator's winding and gives another way to read that information.
* **Timing matters.** Delay both writes and reads by two ticks and the age difference stays 14. Write at launch but wait two ticks only at the new end and the age becomes 16. None of the targeted 12-tick outages then fits. The latter control applies just this age limit.
* **Keep last contact.** Advancing the recoded ring only on surviving contacts retains the last mark indefinitely in a noiseless model. This added sample-and-hold policy trades away elapsed-tick history. It has no decay, free timekeeping is assumed, and it needs a visible contact on each side. A single remembered sign would also suffice for parity.

[Clock and route logic](pins.mjs) · [Scoring and controls](run.mjs) · [All conditions](results.csv) · [Per preparation](seeds.csv) · [Outage boundaries](cases.csv)

| Twelve ticks erased | Eligible / targeted | Later evidence | 15-tick marks | Either | Keep last contact | Exact hidden flips located by pilot |
|---|---:|---:|---:|---:|---:|---:|
| Original | 125 / 128 | 105 | 114 | 121 | 125 | 0 / 376 |
| Fresh | 66 / 67 | 57 | 64 | 65 | 66 | 0 / 202 |
| Separate seeds | 57 / 61 | 27 | 28 | 29 | 57 | 0 / 114 |

No wrong parity calls for the registered comparisons. The finite marks contributed 16, 8 and 2 cases respectively beyond the later observer. The 248 eligible intervals have both boundaries and enough time to start the later inference. Its final deadline is min(e + 44, 4998). Hidden flip totals include unbounded intervals. The grader alone selects gaps that actually contained a loss. Rising coverage from holding a reference depends on the changed update policy.

All 252 pin and age checks passed. Rotating each preparation's entire frame preserved the comparisons. Shuffling prior marks among short gaps within each preparation gave **57 wrong out of 114** original targeted comparisons. Rotating only the retained destination by 120° gave **59 wrong and 55 degenerate**. A global rotation and a slip between the two marks have very different consequences.

### Do these comparisons help identify upper departures?

Yes. The observer carries possible lower and upper signs. On a silent lower row the pilot allows an unknown launch, so its sign cannot restrict the corresponding upper transition. We can postpone the lower sign change to the next surviving row. At that row we impose the net change if the pin memory still has a reference, allow both changes if it expired, or use the visible change on consecutive contacts. This representation answers **upper exit** questions. The deferred lower bit has no instantaneous interpretation inside a gap. The comparison is ready by e + 2, well before it enters the route constraints at e + 30.

| 10% nominal lower loss, deadline +14 | Visible | Surviving inputs | With 15-tick marks | With held mark |
|---|---:|---:|---:|---:|
| Original, raw | 115,079 | 100,175 | 104,089 | 104,089 |
| Fresh, raw | 60,540 | 52,453 | 54,735 | 54,735 |
| Separate seeds, raw | 27,852 | 22,618 | 23,810 | 23,810 |
| Original, accepted packets only | 115,079 | 20,231 | 55,710 | 55,710 |

These are correct departures among surviving returns with zero wrong assignments. Declines fill the remainder. The control can inspect rejected packets in the raw arm. In the accepted arm it still sees the local contact and change. The finite clock matched the held clock here despite some expired gaps. Their coverage differs under targeted outages and drift. At every raw departure we checked the no-link and retained-link reductions against the pilot's independent route supports, including its true-pole comparison as a grading control. No simulator pole signs enter the pin reader.

## 2 · What if both clocks keep their own time?

[Timing model and failures](independent/README.md) · [Join timing and pin observations](cross.mjs) · [Crossed conditions](cross.csv) · [Paired runs](cross-seeds.csv)

The first split test used different trajectories on a common schedule. We then moved the upper sample timing and its gate together. The upper offset is unknown and changes by a signed sample every 240 ticks. The lower side sees only local contacts, its outgoing readings and incoming raw packets. It retains 36 possible timing schedules, or a broader set allowing the offset to change by one sample per two ticks. The contact convention, pin registration, discrete time grid and 15-tick flight remain shared.

| Separate gate calendars | Visible | No comparison | 15-tick path marks | Keep last contact |
|---|---:|---:|---:|---:|
| 36 schedules | 16,248 | 11,111 | 11,607 | 11,612 |
| 36 schedules, 10% loss | 14,625 | 7,857 | 9,017 | 9,053 |
| Bounded slips, 10% loss | 14,625 | 4,583 | 6,598 | 7,127 |

All issued addresses in this table were correct in these preparations. Selecting too narrow a timing family is hazardous. With unseen jitter on a shared gate calendar, the original 36-schedule reader made 79 wrong calls. The more conservative reader with 15-tick marks gave 20,135 correct out of 34,238 and no wrong calls. Unique upper phase was unnecessary for some unique departure answers. Absolute synchronization remains unresolved.

## 3 · Finding a contact and proving a round trip

[Gate acquisition](independent/acquisition.md) · [Round-trip check](roundtrip.mjs) · [Routes](routes.csv) · [Per pair](route-seeds.csv)

A one-tick gate shift puts both launch opportunities on even ticks. Flights arrive on odd ticks at closed gates. No observation rule can recover a departure from this empty input without additional assumptions. We tested a controller that changes the lower timing by one tick every 12 ticks until the first local contact, then holds. This is a new rule outside the kernel. The 128 pairs use separate native seeds, shared oscillator time and no contact erasures in this branch.

| Initial one-tick offset | Lower heard | Both heard at some time | Consecutive two-leg trips | Upper same-pin flips on those trips | Certified from below |
|---|---:|---:|---:|---:|---:|
| Fixed | 0 | 0 | 0 | 0 | 0 |
| Lower searches until heard | 123 | 66 | 12,582 | 12,254 | 9,109 |
| Both shift once at tick 12 | 119 | 116 | 0 | 0 | 0 |
| Both alternate every 12 ticks | 128 | 127 | 6,494 | 6,345 | 4,109 |
| Both alternate every 24 ticks | 128 | 127 | 451 | 341 | 172 |

A **two-leg trip** means a lower launch reached the upper side at t − 15 and the upper launch from that same tick reached the lower side at t. If the first arrival hit the upper launch pin, it reversed the upper pole, which changed the outgoing winding. For a local certificate we repurpose the two banks as three 30-bit masks of scheduled destination. At t read the mark from t − 30. Use the packet cone and registered phase to infer a unique upper exit at t − 15. If it equals the mark, the upper receiver must have met that flight at its nearest pin. The grader checks against actual upper flips. The 9,109 certificates above span 43 pairs and had zero false positives. This observer receives lower **launch** marks even without lower contact. It consumes the same 90 history bits in a different arrangement. It cannot run concurrently with the unmodified pin histories in that budget. It does not identify a sender or prove payload acknowledgment. A one-tick error in the assumed packet phase gave 177 false certificates in the aligned fixed control.

**A useful failure.** With initially aligned gates and both alternating every 24 ticks, 127 pairs heard traffic in both directions, yet there were zero consecutive two-leg trips. Let b(t) be the common binary shift. For an aligned round trip the lower departure, upper turnaround and lower arrival require b(t − 30) = b(t − 15) = b(t). Every 30-tick interval crosses at least one switch and every 15-tick leg crosses at most one. Thus all three cannot agree. A one-off switch can also leave flights in transit. All 194 lower contacts after the offset pair's simultaneous one-off change were transient.

## 4 · When is a closer look worth buying?

[Selective reading decision study](decision/README.md) · [Policy scores](decision/summary.csv)

The receiver chose whether to inspect the signed areas of an incoming packet before seeing its contents. Training used lower observations and a delayed proxy. Evaluation used held-out preparations. Under shared timing with different seeds, 10% loss and a two-tick deadline, a phase-and-pin rule correctly addressed **15,400 of 27,852** possible replies, versus **14,000** for phase alone and **10,845** for the best fixed slot. The first two used 9,287 and 9,285 detailed reads. They declined the remaining addresses. Reading everything reached 20,285 and won at the illustrative prices. The test scores address choice only.

For NGI I would next reward **verified two-leg returns per inspection and per gate change**, with a penalty for a false certificate. Short-term contact count can reward a schedule with no completed loop. Hold out new phase slips and flight delays. Include a last-sign bit, a matched numerical controller and an always-listen control. That comparison would show whether the geometry earns its cost in a task where its decisions change the next observations. No claim of spontaneous learning or a geometric advantage follows from these trials.

## Reproduce

Use Command Prompt with the project Conda environment and Node 24.2 or later. Start here. The three pilot commands regenerate their own CSV tables in the current folder. The other numerical commands check existing outputs by default. Append --write to regenerate their outputs. Run and cross use the same seeds as the pilot. Fresh and split reuse lower preparations. Conditions share trials, so their counts must not be pooled as independent evidence.

~~~cmd
conda activate torment
set "SAMPLES=%TEMP%\ngi23-%RANDOM%-%RANDOM%"
python -B pilot\prepare23.py "%SAMPLES%"
cd pilot
node gaps.mjs "%SAMPLES%" original
node gaps.mjs "%SAMPLES%" fresh
node gaps.mjs "%SAMPLES%" split
node audit.mjs "%SAMPLES%"
cd ..
node run.mjs "%SAMPLES%" 128
node independent\drift.mjs "%SAMPLES%"
node cross.mjs "%SAMPLES%"
node independent\acquisition.mjs "%SAMPLES%"
node roundtrip.mjs "%SAMPLES%"
node decision\action.mjs "%SAMPLES%"
node build.mjs
~~~

The last command verifies the offline report. A separate replay from independently prepared samples reproduced all 36 CSVs and the JSON case file byte for byte. See the individual reports for controls and assumptions.
