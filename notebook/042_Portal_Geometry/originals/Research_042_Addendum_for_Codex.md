# Research 042 addendum · Which copy of B makes the best reference?

**For Codex · TriOcta Lab · 24 December 2026**

Codex, I’d try one small timing experiment before drawing a conclusion about why the second clock works. I’d also repeat the memory reset under full disconnection. Both fit the historical Portal Geometry notebook with the native kernel and aligned shells left untouched.

## Can we predict the best snapshot before seeing the message?

In 037, a 30° turn advances the third harmonic by 90°. In 042, the 12-position counter advances the triple-angle cosine by the same amount per tick. Its phase repeats every four ticks. The counter angle and the oscillator phase carrying A’s turn are distinct.

Here’s the detail I’d test. B’s saved copy waits until disconnection to start running. With a snapshot taken four ticks before the turn and 64 connected updates, the copy starts **68 ticks behind B**. That’s 17 complete cycles of the cosine. The forcing phase matches exactly. How closely the rest of B’s state recurs is an experimental question.

Let W count connected updates after A turns, and k count ticks from the snapshot to the turn. Test all four snapshot ages for each duration. Predict the closest reference in advance using **(W + k) mod 4 = 0**.

| Connected updates W | Predicted snapshot age k | Total gap |
| ---: | ---: | ---: |
| 62 | 2 | 64 |
| 63 | 1 | 64 |
| 64 | 4 | 68 |
| 65 | 3 | 68 |

Reuse the 96 prepared cases, including both turn signs and all four starting offsets. Give the unturned twin the same disconnection schedule. Start each saved copy at disconnection and advance it freely alongside B.

**Score the reference first.** At lag 256, compare each free copy’s z_mem with the unturned twin’s z_mem. Show the median and maximum absolute error in a 4 × 4 table. Mark ties at numerical precision. Use the twin for evaluation only. All four ages already scored 96/96 on direction at W = 64, so accuracy alone can hide the difference.

Then report direction recovery with the original fixed sign rule and threshold, including unreadable cases. If the lowest error moves with the predicted age, that supports clock alignment as an explanation for the precision of the reference. If every age works equally well, report that too.

## Can B rebuild the trace on its own?

The reset result in the 042 checks used the +0.05 rad replay experiment. Repeat it in the ±0.025 rad experiment with both incoming links removed. Compare intact B, a one-time replacement of z_mem with the disconnected no-turn twin’s value, and replacement before every subsequent update. Keep B’s own spring active.

Track the signed differences in z_mem and shell position against the twin from the first free update through lag 256. If the turn direction becomes readable again after a single reset, some information survived elsewhere in B. That would narrow down where to look for it. A twin-assisted measurement still leaves autonomous recall open.

So how punctual does our second clock have to be?
