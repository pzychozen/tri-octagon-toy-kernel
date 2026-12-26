# NGI 18 · Can the clock remember an encounter and learn when to reverse?

[Open the offline viewer](Encounter.html) · [Mathematical argument](theory.md) · [Interventions](trace/README.md) · [Exact seed 24 bounds](ceiling/README.md)

**Yes, with a narrow meaning of memory.** In the 047 observer, one rejected return can change a later route even if its contents are discarded. The sign stores one bit per end. A separate online controller improved the number of matches over always reversing. The experiments leave open how much of the improvement needs recognition.

This is a standalone local investigation. The [047 observer](../../notebook/047_Torus_Return/README.md) and TORMENT remain unchanged. Trajectories are generated with the Lab and read by a new observer. Pole signs, transport, recognition rules and learned counts are explicit additions. No additional oscillator triads participate. The native triad never receives a correction from the observer.

## 1 · A rejected message can leave an encounter trace

At seed 24, start 0°, the packet leaving upper A on tick 4 reached lower C on tick 19. It scored 0.474532 against a 0.99 threshold. It was rejected. With both initial pole signs positive, the meeting reversed the lower sign. Removing just that launch gave a different next route.

We removed all in-flight packets and kept only the two pole signs through 4,096 idle observer ticks. A forced departure at lower C then targeted **upper A** after the encounter and **upper B** without it. The recorded Z was inactive at the query. A standard external probe supplied the readout. The idle rule leaves the sign fixed by construction.

An empty packet, a cyclic channel permutation and an accepted replacement produced the same sign as the rejected original. After one, two and three rejected meetings the probe indicated A, B and A. With k meetings at one end, its sign is the initial sign times (−1)ᵏ. Two encounters cancel. A hidden, fair initial sign independent of the controlled encounter makes the final sign alone uninformative about that encounter. For a learned rule this bit tracks **executed reversals**, which can depend on content.

## 2 · What was learned during a run?

Every run uses 5,000 samples with g = 0.6625, ε = 0.003, λ = 0 and the seed 24 Lab settings unless stated otherwise. In Exchange mode, the combined Z signal selects the active end and letter. We kept scale 0.84, independent fits, 30° relative offset, twelve ticks per turn, 82° tolerance, signed 120° steps and a 15-tick flight. The main starting bearing is 30°. Starting bearing and relative offset are independent.

At 0° on seed 24, timing confines reception to a single direction. Every legal local rule gets exactly 70 matches. At 30°, a [hindsight search](ceiling/README.md) finds a range of 147 to 281 matches. Always reversing gets 215, never reversing gets 231 and the online rule gets 235. No future information is supplied to the online rule. Other seeds have different calendars.

The controller sees the arrival first. At a same-gap meeting it can keep or switch the current pole to choose a departure direction. Otherwise it must keep it. Every currently eligible departure takes place. The flag for the arriving packet and its match score cannot be changed by the new decision.

* The context is the meeting end and whether the incoming normalized complex triad passes the relative test |⟨x,y⟩|² ≥ 0.99. In each context the rule keeps a success count W and trial count N for each of two departure directions. This adds 16 numerical counts and one pending assignment per tagged flight.
* The direction estimate is (W+1)/(N+2). Select the larger estimate, keep the present direction on a tie and explore with 10% probability using a fair choice. Exploration and controls use separate deterministic streams keyed by seed and tick.
* Credit the chosen direction when **its own launched packet** comes due. An accepted return earns one, a rejected or blocked return earns zero. The observer needs a known delay and a deadline for misses. Nonmeeting launches count toward yield and supply no training assignments. The policy has no access to source labels, alternative routes, later ticks or stored payload histories.
* Every online run starts from zero counts. This is a contextual bandit with delayed feedback. The estimates measure sampled immediate reward. They omit the full effect of the pole on subsequent departures and future opportunities.

### 96 unseen receivers

The primary outcome is the number of own packets accepted out of **128,804 due flights** shared across policies. All inputs in this test are genuine. A contact is a reachable arrival. Every policy can change which packets reach comparison. The fixed launch denominator prevents a rule from appearing to learn merely by ignoring more packets.

| Rule | Contacts | Own matches | Reversals |
|---|---:|---:|---:|
| Always flip | 86,483 | 8,999 | 58,953 |
| Never flip | 65,064 | 9,188 | 0 |
| Flip on match | 81,113 | 8,984 | 5,948 |
| Flip on rejection | 85,888 | 9,368 | 50,743 |
| Learn from current verdict and delayed match | 64,150 | **9,686** | 2,510 |
| Ignore current verdict, keep delayed match | 68,973 | 9,627 | 3,588 |
| Random context bit, delayed match | 67,248 | 9,616 | 4,368 |
| Ignore current verdict, reward contact | 74,719 | **9,703** | 3,983 |
| Use current verdict, reward contact | 75,809 | 9,650 | 4,256 |

The online verdict rule gained 687 matches over automatic reversal, or 0.53 percentage points of due flights. The paired mean was +7.16 matches per preparation, approximate 95% interval +3.50 to +10.81. It won on 24 preparations, tied on 65 and lost on 7. Versus the side-only learner the estimate was +0.61 [−0.85, +2.08]. Versus contact-only training without a verdict it was −0.18 [−3.77, +3.42]. The evidence supports an advantage over automatic reversal in this setting. It does not isolate a benefit from knowing the current verdict.

On 64 additional seeds the online rule gave 6,794 matches versus 6,306 always, 6,633 using delayed match alone and 6,714 using contact alone. At g = 0.6600, all four rules tied at 24,064 on another 64 seeds.

Freezing at tick 2,500 initially looked perfect. None of the 5,911 later due launches yielded a match for any primary rule. We kept this negative control and added a freeze before tick 256. With exploration and count updates then disabled, the frozen rule gave 6,788 matches on 116,018 later flights, versus 6,251 always reversing and 6,895 continuing to learn. Neither the table nor the poles were erased. This tests reuse within the trajectory.

## 3 · Same accepted packets with fewer contacts

In a second experiment, we rehearsed all 16 mappings from (end, current match bit) to an absolute direction on 16 separate calibration seeds. We also restricted them to the four rules that ignore the match bit. Scoring used total accepted returns, with smallest rule number breaking ties. Four full mappings tied at 2,890 matches. This calibration was repeated offline and grants multiple passes over each preparation.

The selected rules both choose −120° at an upper meeting. At a lower meeting, the side rule chooses +120°. The verdict rule chooses +120° on a match and −120° otherwise. Each action sets a target sign. It flips the pole only if needed.

| Cohort | Side contacts | Verdict contacts | Same accepted packets | Different accepted packets |
|---|---:|---:|---:|---:|
| 96 test seeds | 111,651 | 65,510 | 9,603 | 0 |
| 64 fresh replication seeds | 76,996 | 45,419 | 6,749 | 0 |
| 64 seeds at g = 0.6600 | 26,744 | 26,744 | 24,064 | 0 |

On the first two cohorts the verdict rule removed 79,137 contacts and added 1,419. **All 16,352 accepted launch identities were identical** under the two rules. Each of the 79,137 side-only contacts occurred after the last tick on that trace where either individual direction could have yielded a match. The audit checked each packet at its own arrival. This last possible match is a retrospective diagnostic that the clock never receives.

Thus the main saving occurred during a tail with no possible relative matches. The same number of packets was sent. Contact savings imply fewer signature comparisons only for an implementation that evaluates signatures on demand. No physical energy saving is established. The difference was discovered after calibration, then checked on independent seeds. The change in coupling removed it.

## 4 · When the lesson fails

With a known-delay parity comparator the online learner fell to 73,906 own matches versus 85,033 always. Using absolute bearing gave 51,639 versus 64,153. These change both the labels and opportunity to earn rewards. The original conclusion depends on the reader.

We also replaced about half the payloads with an unseen paired seed's triad from the same departure tick, keeping the receiver trajectory fixed. The relative learner accepted **4,780 of 64,128 own** and **18,333 of 64,676 other** packets. This includes missed contacts in both denominators. Flight-time parity gave 37,469 own and 16,448 other. Shared bearing gave 26,246 own and 7,199 other. Counts of false matches remain large. The policy earns the same reward for a false match. Similarity cannot authenticate origin.

**Follow-up in [NGI 19](../NGI_19_Attention/README.md).** When a rule routes away from later contacts, how can it tell whether a useful signal has returned? The next study compares scheduled checks and an inner listener, accounting for missed and false detections.

## Evidence and reproduction

[History rows](histories.csv) · [Paired summaries](summary.csv) · [Controller counts](credits.csv) · [Per-packet comparisons](matched.csv) · [Calibration](calibration.csv) · [Seed 24 display events](example.csv)

Use Node 24 and a Command Prompt with the Lab environment. The scripts use the [Lab](../../notebook/TriOcta_Lab) from this checkout. Run from this folder. Checks compare the archived files directly. Use `--write` on the Node studies only to regenerate files.

~~~cmd
conda activate torment
set "SAMPLES=%TEMP%\ngi18-%RANDOM%-%RANDOM%"
python -B prepare.py "%SAMPLES%"
python -B prepare.py "%SAMPLES%" --replicate
node trace/check.mjs
node ceiling/ceiling.mjs --check
node trial.mjs "%SAMPLES%"
node scores.mjs
node matched.mjs "%SAMPLES%"
node view.mjs
~~~

The primary test pairs even seeds 4100 through 4290 with their odd successors. Calibration uses even seeds 3100 through 3130. Seed 24 is descriptive only. The replication uses 6100–6163 and the change of coupling uses 6164–6227. Three full trajectories crossed with six unmixed configurations and both original policies reproduced 36 Lab replays. Perturbing later verdicts preserved earlier decisions. Errors are paired across receiver preparations, not independent packets. Intervals use the mean difference ±1.96 standard errors with no multiplicity correction. Variants are exploratory.

[Observer](observer.mjs) · [Trial](trial.mjs) · [Offline reader builder](view.mjs) · [Optional Firefox smoke test](browser.mjs)

For a browser check, run `node browser.mjs` with Firefox installed. Set `FIREFOX_BIN` to an alternate executable path if needed.

In the CSVs, `base` is the 30° start. `zero` changes the start only. Short and long change the delay to 5 and 31. Mixed tests use simulated substitution. The reference `always` flips locally and `hold` never flips. `positive` sets +120° when permitted. `coin` chooses a fair direction. `learn` is the online verdict rule, `blind` drops the current bit and `sham` replaces it with a random bit. `touch` and `touchWithBit` reward any contact. `fitTable`, `fitSide` and `fitFixed` are frozen calibration winners. The late windows group outcomes by launch tick and decisions by meeting tick. Output arrays describe one simulation many ways. Avoid summing policies, overlapping windows or the same seeds across conditions.
