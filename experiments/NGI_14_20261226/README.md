# NGI 14 · Two lessons, one clock

[Open the offline clock](Nine.html) · [Methods and reproduction](methods.md) · [Original handoff](NGI_14.md) · [Pilot replay](pilot.txt) · [Bars and simplex comparison](comparison.md)

**The seven existing receiver triads can hold two independently writable three-way choices.** There are nine ordered pairs, including three pairs where both choices happen to agree. In the clean test, every pair could replace every other pair. The two-clock apparatus did not need either of the two extra triads used for the NGI 13 continuous timing vector.

The result is specific to the experimental Research 042 receiver. A lesson here says which of O3, O10 and O0 to avoid, each paired with I1. It does not recover a full timing vector, confidence, a prior lesson for undo, or the reason a choice was made. Nine usable symbols amount to \(\log_2 9 \approx 3.17\) bits at equal probability. There is no reserved blank among the nine.

## Try it

1. Pick different openings for A and B in the matrix. The row chooses A and the column chooses B. Advance 4,096 updates. The readout sees the current seven triads. The highlighted cell lets you grade the answer.
2. Choose **Relative phase + counter**. Press **All +120°** and then **Outer +120°**. The first turn preserves the reference relationship. The second changes it while all five old gaps remain intact.
3. Choose **Two counter differences**. Both phase turns are harmless to these labels. Moving counter 2 by four changes B even though it leaves the driving cosine alone.
4. Choose **Two counters + phase check**. Try either isolated disturbance. Reset and try **Both at once**. A matching double error is accepted. This illustrates the cost of making an incorrect word look like another valid word.

The clock runs the original isolated free update locally in the page. The results below it summarize separate recorded experiments. The seven phase hands are a diagram of the receiver. A turn of the complex coordinates does not imply a rigid-body turn of the physical shell.

## Where the nine states live

Let \(S_i\) be the complex sum on face \(i\). Write \(Q\) for the nearest of the three calibrated panel directions, allowing refusal at ties. Let \(c_i\) be the counter of that same face. All counter differences below are reduced modulo three.

| Reader | A | B | Critical condition |
|---|---|---|---|
| Your original pair | \(Q(S_3)\) | \(c_2-c_3\) | Fixed phase reference and aligned updates |
| Two phase groups | \(Q(S_3)\) | \(Q(S_1)\) | Two stable absolute bearings |
| Relative phase and counter | \(Q(S_3\overline{S_1})\) | \(c_2-c_3\) | New cross-group comparison and aligned updates |
| Two counter differences | \(c_6-c_3\) | \(c_2-c_3\) | Direct counter access and aligned updates |
| Two differences with a check | Same | Same | Also require \(Q(S_3)=(A+B)\bmod3\) |

**My choice for the current simulator is the two counter differences.** This preserved absolute phase and all tested signed products. Only faces 6 and 2 need counter writes. Face 3 is the shared reference. A common tick leaves both differences unchanged. Losing a tick on that reference can corrupt both symbols.

**For the geometry question, the relative phase result is the most informative.** The five existing pair measurements leave two groups free to rotate independently. Measuring between faces 3 and 1 with the existing three panel powers makes one extra relationship observable without an external angular axis. Under a shared rotation of both groups, the new relationship survives. Under arbitrary independent rotations of the groups, it vanishes as a trustworthy label.

## Did two actual lessons arrive?

Each teacher supplied its own six-window registration followed by a teaching revolution. The first and second lessons were written in both possible register orders. Unknown common rotations were applied before the second transmission and halfway through 4,096 free updates. There was no receiver reset, lookup of the original bearings, or reward during that hold.

| Read both lessons | Correct pairs out of 1,152 |
|---|---:|
| Fixed phase chart plus counter | 409 |
| Relative phase plus counter | **1,152** |
| Relative reader after an additional 120° inner-only turn | 0 |

Each pair appeared 128 times per method. The counter alone remained correct throughout. These 1,152 cases reuse a balanced bank of 192 teachers. The relative reader adds a particular measurement. It cannot be obtained from the five old differences alone. [Spring measurements, registration controls and readout](relay/README.md) · [Each two-lesson trial](relay/dual.csv)

## Does the second lesson buy anything?

In a separate test, the two contexts had the **same favorite**. The remaining two probabilities traded places, making the request mix 50/45/5 in A and 50/5/45 in B. Each turn an external context cue selected a stored response. The scheduler changed law only at the common seam of two full revolutions. Fresh signs never served as rewards.

| Motion policy | Correct signs of 230,400 | Accuracy |
|---|---:|---:|
| Two stored lessons, correct cue | 138,452 | **60.09%** |
| Two explicit numerical labels | 138,452 | 60.09% |
| Apply lesson A in both contexts | 135,241 | 58.70% |
| Uniform | 134,174 | 58.24% |
| Use the wrong cue | 131,971 | 57.28% |

The gain over using A for both was **3,211 correct signs** or **1.394 percentage points**. The approximate paired interval over 32 balanced simulation batches was +1.296 to +1.492 points. The four clean two-label codes tested here reproduced every numerical-control decision. When the two contexts called for the same opening, all gave **69,259/115,200**, including the one-lesson control. That is the expected null result.

This test begins with registered counts. The two-transmission experiment above tests how counts arrive. The studies establish complementary parts of the mechanism. The cue, write protocol, routing law and packet boundaries are supplied. Inferring the current context independently remains open. [Recorded scores](scores.csv) · [Matched histories](contexts.csv)

## Did the new lesson disturb the old ones?

* **7,776 disconnected replacements** covered all 81 ordered transitions in each of 24 new preparations for each of four codes. All recovered both requested symbols. The maximum shift of an older gap was below \(4.1\times10^{-15}\) rad. [Every replacement](transitions.csv)
* **14,976 guarded trials** on 192 underlying preparations passed the original signs, ±5° tests, gains, width and boundaries, map and strict undo. The seventh face did its inspector or provisional voting job in separate layouts. Undo restores the earlier protected task. It does not restore an overwritten route. [Guard report](guard/README.md)
* **Independent group turns exposed a failure.** The active old controllers passed all 5,404 visits, while only 581 two-phase words survived. In the separate inspector replay both counter labels survived every one of 4,608 visits under those same turns. [Controller totals](guard/legacy.json)
* The original single-lesson appendix reproduced 138,507 correct signs in 230,400 fresh packets and all 103,738 inspector decisions. Replaying the original NGI 13 streams instead gave 138,533 for the trit, 138,217 for the two-extra-triad copy and 133,437 for uniform motion. The packet sets differ. [Pilot](pilot.txt) · [Live replay](relay/summary.csv)

## When should the clock doubt a lesson?

The continuous contact advantage crosses zero at an avoided share of one third. On a 360-tick turn the crossover ranges from 33.33% to 34.55%. Pausing after more than 20 of 60 requests helped when traffic changed slowly and hurt when it reversed every block. With unequal sensor noise, the sign of the **decoding** advantage could reverse while physical contact was unchanged.

A new contact check detected all 192 persistent routing swaps that request counts missed. It also overreacted to intermittent glitches. The original lesson was preserved through all 11,520 policy streams. [Traffic, timing costs and failure cases](traffic/README.md)

## Scope

No extra oscillator triads were added to the seven-cell receiver. The experiment uses explicit reads and writes, an independent payload source, measurement templates and temporary controller state. The two counter labels use digital state already present in the simulator. They are invisible through the periodic drive alone. In the phase-setting variants absolute \(J\) can change, affecting historical modes that use it. Nothing here establishes spontaneous learning, a new physical interaction, or a maximum capacity for NGI.

This is a standalone local experiment. The native kernel, original Lab, accepted reference and earlier research files were left unchanged.
