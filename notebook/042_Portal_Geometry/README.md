# 042 · Can B keep its own phase and still register A’s turn?

**042 × 043 × 044** · [Can B remember after the gate closes?](gated_pair/README.md) · [Interactive results](gated_pair/viewer.html) · [Reproduction](gated_pair/METHODS.md). A separate one-way experiment uses seven actual gate ticks, clamps B’s accumulator from preparation and tests the receiver alone.

[Carrier study and Channel swap in the clock](../TriOcta_Lab/PORTAL.md#carrier-study) · [Peak timing check](channel_swap/README.md#does-the-swap-move-the-peak) · [All trial peaks](channel_swap/peaks.csv)

**Channel swap** · [Can B tell when channels 0 and 2 trade places?](channel_swap/README.md) · [Paired traces](channel_swap/paired.png). At equal starting J, the two orders gave different memory responses on the first free tick.

**Oscillator reset study** · [Which parts of B carry the turn?](carrier_study/README.md) · [Interactive viewer](carrier_study/inspect.html) · [Comparison plot](carrier_study/carriers.png). B's relative magnitudes retained the direction at disconnection. Its total norm reproduced the original memory recovery window.

**Follow-up** · [Clock alignment and memory regeneration](TIMING_AND_REGENERATION.md) · [All four tools in TriOcta Lab](../TriOcta_Lab/PORTAL.md). The review below records the findings before implementation.

**24 December 2026 · Portal Geometry on the Shell Lattice**  
[Notebook](../START_HERE.md) · [Historical paper](originals/Portal_Geometry_Shell_Lattice-1.pdf) · [Source and checks](checks.md) · [Research 041 question](../041_Dual_Planar_Instability/SEED_RELATIONSHIPS.md) · [Reproduction instructions](checks.md#reproduce)

**Yes, for the prepared pairs in this historical model.** B’s common phase kept its starting label while a small change in A’s phase became readable in B’s amplitude, shell position and smoothed signed product. After disconnection, the most useful measurement was the difference between B’s memory and a saved copy of B evolved under its own dynamics.

These are numerical interventions I added for this review. The paper describes the original pair and parameter scans. The two machines here have independent states. The two sizes of the folded Tri-Octagon in the main clock still share one state.

## Which changes can reach the other side?

![The original phase and its reflection have equal sine. B responds to a small turn and stays unchanged under reflection.](reflection.png)

The historical interface passes two real numbers from A to B, its bounded norm ρ and its proximity p to the throat. Where p comes from matters. A turn can change A’s signed product J, which changes its memory, shell position and hence p. That scalar affects both B’s oscillator gain and its restoring force. B can register the change without copying A’s phase.

* I rotated all three of A’s settled oscillators by +0.05 rad (2.86°), keeping their magnitudes and all of B fixed. At tick one B was identical to its control. At tick two its norm changed by −1.09 × 10⁻⁹. At tick 64 the difference was −6.88 × 10⁻⁷. Replacing both incoming readings by the unturned history gave zero response.
* I then reflected A across the imaginary axis, Ω → −conj(Ω). That moved the common angle by about **161°**. The real components changed sign while J, ρ and p were preserved. B’s oscillator vector and shell matched the control at every one of the 512 ticks checked.
* Ordinary conjugation Ω → conj(Ω) reverses J. It did reach B. The extra minus sign in the invisible reflection is essential.

For an aligned triad the signed product is proportional to sin θ. The two angles θ and π − θ therefore have the same value. The [full reflection argument](checks.md#which-part-of-phase-is-visible) also works before alignment under the stated regularity conditions. This gives the observational experiment a positive and a negative control. The size of the rotation alone does not predict which changes B detects.

## What remains after the connection closes?

I first compared 64 pairs of independently prepared angles and both turn directions. After 64 ticks I substituted the same unturned donor history for both signs. A fixed sign rule on B’s memory recovered **128 of 128** directions 256 ticks later at a 10⁻⁹ threshold. Blocking from the beginning left no readable differences. Replaying a different donor’s history, with the replay sign balanced independently, gave a 50% score. The receiver retained its own phase label in all three conditions.

Then I removed both incoming terms completely, halved the turn to ±0.025 rad, changed the angle pairs and tried four start times. This second experiment has 96 deterministic cases. B keeps its throat spring. No signal from A reaches B after tick 64.

![Three ways of comparing receiver memory after both links are removed](retention.png)

At 256 ticks after disconnection, **the same observed B gave two very different answers**.

| Reference subtracted from B’s current z_mem | Correct turn signs | What the comparison requires |
| --- | ---: | --- |
| B’s own pre-turn value | 48 / 96 | One stored number |
| B’s stored state run alone | 96 / 96 | A saved receiver state, elapsed ticks and its free update |
| A matched pair with A left unturned | 96 / 96 | A separate control experiment |

The free copy is an exploratory follow-up motivated by the 48/96 result. Save B four ticks before A turns. At disconnection, start the saved copy under B’s free update. Advance it once for every subsequent real tick. The settled pair repeats closely every four ticks and the writing interval is 64 ticks. This gives the copy the right starting conditions without consulting A’s turn or a future observation. Offsets of one to three ticks were less precise and still gave 96/96 at the same delay.

In the simple before-and-after comparison, the median absolute shift at 256 ticks was about 0.000811. A’s directional contribution was only about **0.000000002**. Subtracting the free copy removed the much larger shift caused by disconnection itself. B’s common angle still identified which of the four receiver preparations it came from in every case.

**Resolution matters.** At 512 ticks all 96 residuals were below 10⁻⁹. At 256 ticks a 10⁻⁸ threshold would also miss all 96. The historical update explicitly smooths J with a 0.99 carry coefficient. This is a finite, small, model-dependent trace. There was no added noise. The experiment uses a known clock, prepared phase labels and a stored reference. It establishes neither autonomous recall nor reliable storage on arbitrary seeds.

## What the historical runs establish

* The 6,000-step default reproduces the opposite J readings near ±0.193739 and the center’s s5 label in all samples. With both links disabled it still has cancellation score 1 and s5 in every sample. The center label alone cannot establish exchange.
* The [three scans](sweep_slots.csv) reproduce **102 stable slots out of 105**. Removing repeated settings gives [88 stable out of 91](sweep_unique.csv). All three escapes kept opposite signs. Nine settings used the script’s −1 correlation fallback for nearly constant readings.
* Conjugation ensures opposite J for this paired evolution in the regular regime. A simple [different start](birth_sign.csv) makes both signs reverse together by tick two. The original prepared pair shows sign persistence over its run. A universal sign invariant would require stronger premises.
* The supplied equations set a target at ln φ. Translating the target and both shell coordinates together preserves the dynamics in relative coordinates. The test at ln 2 gave the same oscillator trajectories. The question of why the wider construction selects φ belongs to that wider construction.

## Four observational tools I would add to the clock

1. **Portal pair** — Scrub both historical machines together. Show J signs, cancellation, intrinsic chirality, shell motion and center label separately. Include a switch for removing both links.
2. **Stability map** — Browse the three original slices with duplicate settings linked, correlation fallbacks marked and the three escapes inspectable.
3. **Phase probe** — Turn, conjugate, reflect or rescale only A. Inspect the first changed tick and isolate the density, proximity and spring paths. Compare directly with a blocked input.
4. **Memory after disconnection** — Compare B’s starting label and the donor sign side by side. Switch between a frozen value, a free-running receiver and the no-turn control. Move the threshold and time cursor. This and the phase probe are my first choices.

The new measurements belong to this notebook. No app, native kernel, production memory system or accepted reference files were changed.
