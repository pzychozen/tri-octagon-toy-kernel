# Which gap sent this return?

**The inner observer identified all 220,844 source gaps using the history of its two local pole transitions.** With only arrival ticks, ends and incoming pin letters, a conservative observer identified 24,434 immediately. Waiting up to one more flight raised this to 176,563. A counterexample shows why waiting cannot always settle the question.

These tests use the original 047 Exchange geometry and local flip policy, 30° start, 15-tick flights and 82° reach. We replay 128 preparations each from seeds 15100–15227 and 25100–25227. Contacts include 194,566 payload rejections. All counts below are contacts, clustered by trajectory. Seed 24 is a separate example. The task locates a departure on the same observed route. It does not identify a sender, recover the seed, locate a fully blocked flight or supply a communication link between separate systems.

## The two nearly identical seed 24 bearings

Both arrivals **left upper B**. Their launch directions differ.

| Local arrival tick | Actual incoming gap | Departure tick | Upper pole just after that update | Recovered source | Using the upper pole at arrival |
|---:|---|---:|---:|---|---|
| 2,204 | Lower C | 2,189 | −1 | Upper B | Upper B |
| 2,258 | Lower A | 2,243 | +1 | Upper B | Upper C, wrong |

See [seed 24 readings](seed24.csv). At both launch ticks the inner observer also saw a contact, giving a separate check from the nearest bearing.

## Online inverse with two end sensors

Number A, B, C as 0, 1, 2. At tick t a local contact reports the active end, unrounded horizontal bearing and whether the active pole changed. Use the sole pin within reach, or in an overlap choose the nearest if the pole changed and the other pin if it held. This is GPT's equality-bit sensor. The original simulator still tests the true arriving letter to decide the change. The observer requires access to this change at both ends. It receives no launch marks, directions, signatures, seeds, scores or internal queue entries.

Let d denote the reconstructed arrival letter. The opposite end sent the packet at k = t − 15. Let p be that end's pole **after** contact processing at k. The signed turn is −p, so recover the source letter as

    j = (d + p) mod 3.

The 047 poles start positive. Every reversal occurs at an observed encounter under the local policy. Advancing each polarity by its observed reversal parity through k therefore gives p exactly. The observer can maintain two delayed signs and a 15-slot queue of no flip, upper flip or lower flip. Under the alternating schedule the end can also be inferred from registered tick parity. Absolute time is unnecessary. The answer k uses the observer's own clock origin. Shifting the entire local history by the same constant leaves every letter unchanged.

| Control | Correct | Wrong | Undecided |
|---|---:|---:|---:|
| Reconstruct through k | 220,844 | 0 | 0 |
| Use sign at t | 122,464 | 98,380 | 0 |
| Use sign at k−1 | 123,243 | 97,601 | 0 |
| Use sign at k+2 | 123,240 | 97,604 | 0 |
| Read nearest bearing only if another contact was seen at k | 128,022 | 0 | 92,822 |
| Hide both initial signs, calibrate as events occur | 195,972 | 0 | 24,872 |
| Hide initial signs, allow full retrospective calibration | 208,132 | 0 | 12,712 |

The bearing shortcut works because Exchange always launches from the nearest letter at a contact, even on rejection. When both k and t have contacts, the letter difference j−d fixes the source pole at k. This calibrates that end without knowing its starting polarity. Continue counting changes from there. Retrospective calibration permits using a later anchor to label earlier flights at the same end. Unknown means hidden from the decoder, with the original standard starting signs retained by the simulator.

## Arrival timestamps and letters alone

After the initial pin readout, discard all bearings and changes. Equivalently, grant the correct contact time, end and physical arrival letter to this control. At each source tick k compare the arrival there, if any, with the letter delivered at k+15, if any. A new launch at k is certain when either observation exists. Recorded absences of arrivals may include blocked flights.

Write a for the incoming letter at k and d for the incoming letter at k+15. The possible post-launch signs q give j = d + q modulo 3.

* If a is absent, the pole could not have flipped at k.
* If both letters exist and agree, j must differ from a, so the pole also held.
* If both exist and differ, the pole **before k** must be the unique sign congruent to d−a modulo 3. To see this, either j = a and q = a−d with a reversal, or j is the third letter and q = d−a with no reversal. Both choices give the same earlier sign. The post-update sign remains ambiguous.
* If a exists but d is absent, we conservatively allow either post-update sign. We do not infer a particular reason for the missed contact.

This two-state filter is applied separately at each end. A singleton gives a certified answer. An ambiguous set can include unrealizable alternatives because the filter ignores some geometric exclusions on missed contacts. We make no claim of maximal recovery. The first later unequal two-contact constraint can identify an earlier undecided sign if no intervening unobserved outcome has broken the chain. The code checks these decisions against a backward pass over the transitions and the recorded sources.

| Extra ticks allowed after arrival | Known starting signs | Hidden starting signs |
|---|---:|---:|
| 0 | 24,434 | 0 |
| 15 | 176,563 | 152,199 |
| 30 | 177,568 | 153,271 |
| 60 | 177,568 | 153,439 |
| Through end of replay | 177,568 | 155,455 |

All reported answers were correct. Additional waiting uses later evidence and cannot be credited to immediate recognition.

**Ambiguous even with the complete arrival record.** In a constructed 047 geometry replay, activate lower B at 0, upper at 15, lower B at 30 and no further openings selected by Z. The first arrival is upper A at 15. An upper bearing of 40° selects A and reverses its pole. A bearing of 20° selects C and holds. In both cases lower B receives at 30. Both complete contact records are identical in time, end and incoming letter. The launch at 15 came from different gaps. This uses two specified Z streams in the real Exchange observer. No claim is made that these exact streams were produced by the native recurrence.

## Lost observations

Erase whole sensor events after contact processing using one fixed pseudorandom stream per seed. The remaining transition bits are correct before/after readings at their own tick. No corrections or resynchronization are supplied.

| Erasure | Observed | Wrong with missing treated as held | Certified from linked bearings | Linked method undecided |
|---:|---:|---:|---:|---:|
| 10% | 198,741 | 88,266 | 103,521 | 95,220 |
| 25% | 165,335 | 73,746 | 71,665 | 93,670 |
| 50% | 110,159 | 49,053 | 31,719 | 78,440 |

Even a single missed reversal changes subsequent parity until the next missed reversal on that end. The linked-bearing method only answers when the launch-tick contact itself survived. It made zero wrong assignments in this test. Neither method handles unannounced changes to the travel delay or sensor registration.

## Raw bearings without pin labels or pole readings

The [raw observer](bearing.mjs) receives only the time, end and unrounded bearing of each eligible arrival. It keeps possible signs at both ends and possible turns over the last 15 ticks. At time t, consider k = t − 15. If a contact was observed at k, its nearest letter fixes the launch. Otherwise that launch did not coincide with a contact, so the sign held. Keep every reachable arrival letter consistent with that launch and the possible signs. Equality to the nearest letter at t implies a flip. If more than one sign or turn still fits, keep both. No later observations enter a decision. This relaxed filter may retain impossible combinations.

It found 137,196 exits immediately with known initial signs, including 128,022 from contact pairs. Hiding the initial signs reduced that to 133,788. Neither arm gave a wrong answer. With a single upper return at 46° at tick 15, a launch at tick 0 from lower B reaches A and a launch from lower A reaches C. Both generate identical complete records of time, end and angle if the remaining Z values are inactive. The scripted example demonstrates the ambiguity under the Exchange routing rule.

## Recovering after lost events

Restore the local change sensor and use the same erasures as above. Every observed pair at k and k+15 lets the receiver reset the sign at k to the modular difference between the exit and arrival. Between those pairs the observer assumes missing observations were holds. The assumption can still fail.

| Erasure | Wrong before | Wrong after | Sign corrections |
|---:|---:|---:|---:|
| 10% | 88,266 | 14,385 | 10,618 |
| 25% | 73,746 | 26,906 | 17,511 |
| 50% | 49,053 | 29,680 | 12,884 |

See [bearing and sign recovery by preparation](bearing.csv). A sign correction changes how several subsequent returns may be interpreted. It does not recover missed packets.

## Replay

Use a Conda-enabled Command Prompt in this directory. SAMPLES points to the generated 047 binary recordings for seed 24 and the two cohorts. The script imports the read-only NGI 18 wrapper.

~~~cmd
conda activate torment
node origin.mjs "%SAMPLES%"
node bearing.mjs "%SAMPLES%"
~~~

Append --write to regenerate the [source ledger](source.csv), [erasure controls](sensor-loss.csv) and [seed 24 examples](seed24.csv). The [code](origin.mjs) separates contact sensing, source inference and grading. The 047 model and native dynamics stay unchanged.
