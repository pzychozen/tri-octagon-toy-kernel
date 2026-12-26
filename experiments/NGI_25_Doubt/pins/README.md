# Three pins for three possible flight times

**One independently reversible mark per pin works if we give it a place to live.** The existing 047 gap axes are fixed. The NGI 23 display keeps a rolling 15-tick record, which expires before this decision. A permanent sign on each arrow would itself add three bits. Here A, B and C label the hypotheses 18, 19 and 20. This assignment is programmed. It does not depend on the letter heard.

## A pin register on the existing portal clocks

The seven NGI 15 Research 042 auxiliary oscillators have counters modulo 12. Advancing one by four preserves its forcing term in exact arithmetic because the cosine argument advances by a full turn. We encode an allowed delay by difference 0 modulo three, an excluded delay by difference 1 and a detected fault by difference 2. The visible arrow points outward for 0 and inward for 1.

| Mark | Read, modulo three | Advance on exclusion |
|---|---|---|
| A, 18 | c₀ − c₁ | c₀ by 4 |
| B, 19 | c₅ − c₁ | c₅ by 4 |
| C, 20 | c₃ − c₁ | c₂, c₃ and c₆ together by 4 |

The grouped C move preserves the two installed lesson differences c₂ − c₃ and c₆ − c₃. The tendency c₄ − c₁ and the angular vote are untouched. A repeated exclusion never toggles a mark back. Simultaneous ticks preserve all differences. These three additional coordinates use the remaining three independent relative counter differences in this layout. A counter reader and writer are required. The visible pin arrows are a readout.

[Protection replay](protected.csv) used 24 preparations per inspector and voting layout, all eight words and 3,072 immediate replacement-and-return checks. All **384/384** words survived 4,096 disconnected portal updates, a common rotation and the pre-existing strict undo procedure. The greatest discrepancy in shell variables versus untouched controls was 4.45 × 10⁻¹⁶ or less. The intervention preserves the tested protected gaps, old vote, lesson words and restored map. Undoing a previous correction leaves the current delay marks intact. Undoing an exclusion itself needs the old mask or a record of newly removed bits.

* Turning the outer group alone by 120° preserved the mask but changed the old cross-group vote in all 384 trials. A common turn of arrows and reference preserved all signs. For a slipped reference the projected sign becomes ambiguous at 90° and reverses beyond it in the tested [rotation scan](rotation.csv).
* A [counter fault](faults.csv) of +4 or +8 applied to one assigned group caused 1,152 detected refusals and **1,152 silent wrong words**. A third branch is incomplete error detection.

## Packing the evidence

At a heard contact, read previous lower eligibility at ages 36, 38 and 40 **before** advancing the ring. Intersect these three bits with the survivors. The reader receives no true duration or upper state. The direct historical lookup serves as a comparator. Each portal update in this replay advances the counters only. The separate protection replay above runs the actual auxiliary oscillators.

| Lower cohort | Ordinary histories ruled inconsistent with reply-only | False stops among reply-only histories |
|---|---:|---:|
| 115100–115227 | 810 / 3,072 | 0 / 3,072 |
| 135100–135227 | 842 / 3,072 | 0 / 3,072 |

The 40-bit shift register, a 20-bit alternative indexed by every second tick and the direct lookup agreed at **1,119,061 contacts**. Counter readouts matched the three-bit digital mask. The compact version requires fixed lower parity and equal fixed integer one-way delays. The underlying implication also assumes a shared eligibility history for live and recorded sources. These claims do not extend to an unrelated donor or variable flight time. Six of eight words occurred as terminal masks here. The separate register suite exercised all eight.

The digital baseline needs 43 logical bits, or 23 under fixed parity, plus clock and policy timers. The JS lanes model that packing, with extra arrays retained for auditing. The portal version still needs eligibility storage, a tick reference and access to the four counters read by the three differences. There were 5,763 mask changes, 15,758 individual counter adjustments and 41,408 enrollment adjustments. [Summary](packed.csv) · [Episodes](episodes.csv)

**Cost ceiling.** Relative to continuing 48-tick retries, the mask earned 274.74 extra points in the 115100 cohort and 476 in the 135100 cohort before charging for observation. For the first cohort let h price one compact history advance, r one three-pin contact read and w one individual counter adjustment, including setup. The advantage survives only if

    15,360,000 h + 566,736 r + 28,557 w < 274.74.

With everything else free this permits 0.000485 points per contact read, approximately. The full ring doubles the history-advance count. The digital comparator makes identical decisions, so no extra cost over digital storage is justified by higher return yield in this experiment.

## A different question about the native triad

The preceding counters are auxiliary. To test the native model separately we wrote the three signs directly into initial oscillator phases along the 047 directions 90°, 210° and 330°. Each trial then ran the unchanged TORMENT step with the 047 parameters, g = 0.6625 and λ = 0. No memory flag was fed back.

1. **Direct signs failed.** Keeping the three native seed magnitudes and measuring each channel along its assigned direction gave 512/512 words initially, 10/512 at tick 1, 512/512 at tick 2 and **372/512 at tick 4,096**. At that last tick it never recovered all-on or all-off. A common nonzero vector cannot have three strictly positive projections on axes that sum to zero. This explains an obstruction near common alignment. [Native scan](native.csv)
2. **An unequal-radius initialization separated all eight bearings.** Write Ωⱼ proportional to σⱼ rⱼ uⱼ, with signs σⱼ, radii 1, 2, 3 normalized by √14 and the three unit pin directions uⱼ. Read the direction of ΣΩⱼ against the eight possible normalized sums. They are separated by at least 16.1021°. In 16 common-scale preparations per word this recovered **128/128** at tick 4,096, also 128/128 with uniform per-radius perturbations up to 1%. At 10% it gave 124/128 both initially and finally. A common rotation of state and decoder preserved decisions. A stale reference recovered only 18/128 clean words and separate channel rotations 26/128. [Bearing scan](bearing.csv)
3. **A late local rewrite failed.** Negating a single channel of the clean unequal-radius state changed the decoded word to the intended neighbor in 384/384 initial tests and **0/384** at tick 4,096. The information had become collective. A separate controller rotated all three channels by the angle between the old and new code directions. All [64 directed transitions](edit.csv) at unit scale held immediately and after another 4,096 steps. Reversing the known rotation restored Ω to within 10⁻⁹ of its untouched evolved twin. Z also agreed within 10⁻⁹. With zero additive terms and noise the native update commutes with common phase rotation. Relative products and norms are invariant. All 56 nontrivial edits changed absolute Ω and can disturb other absolute-phase readings.

The unequal radii and collective edits are proposed input and readout rules. This shows a labelled angular code in one shared bearing, with no evidence that three native pins acquired individually writable memory. The old protection checks belong to the portal register, and do not certify this native preparation. No native equation was changed.

## Reproduce

From this directory use a Conda-enabled Command Prompt, the sibling NGI studies, the local toy-kernel checkout and Node 24.24. Reuse an existing pilot sample directory or prepare one. Each study checks its tables by default. Append `--write` to regenerate, passing the checkout as the first argument to the older portal imports.

~~~cmd
conda activate torment
set "SAMPLES=%TEMP%\ngi25-%RANDOM%"
python -B ..\pilot\setup25.py "%SAMPLES%"
node store.mjs ..\..\..
node packed.mjs ..\..\.. "%SAMPLES%"
python -B native.py
python -B bearing.py
python -B edit.py
~~~
