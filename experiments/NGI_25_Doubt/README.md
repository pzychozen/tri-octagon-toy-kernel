# NGI 25 · One more opening?

[Open the local replay](Doubt.html) · [Three pins](pins/README.md) · [Retry study](judgment/README.md) · [Pilot and counterexample](pilot/README.md)

**The clock can eliminate an explanation and still act on a reason to investigate.** When the one-way flight time was hidden, three existing portal counter differences carried the surviving possibilities. A controller using the NGI 10 doubt rule spent 2,853 extra attempts after all three possibilities were gone. Its performance depended on how the clocks were timed. The strongest simple rule by net points on that test suspended extra attempts once the pins were empty.

The 047 Exchange simulation uses the lower observer as the inner clock and the upper partner as the outer clock. They have different seeded trajectories on a shared tick grid. A productive return means that the lower launch reversed a live upper pole and the corresponding transmission reached the lower end. Each such return earns one point. A launch costs 0.01, with another 0.02 for a quiet retry. A recorded return earns no reversal reward. The simulator grades these outcomes separately. The local learner only receives its own opening availability and contacts.

## Why two apparently identical successes can call for opposite decisions

| Lower seed | Contacts at A | Extra launch | Upper B switches − to + | Return changes C to A | Productive returns without → with |
|---|---|---:|---:|---:|---:|
| 115100 | 463, 757 | 783 | 803 | 823 | 30 → 100 |
| 175132 | 198, 220 | 366 | 385 | 404 | 62 → 13 |

Both trajectories first allow 18 and 20, then only 19. Both receive a changed letter after a productive retry. By the end of the two 5,000-tick runs the changes have opposite signs. The observations and timings are different in other respects. This pair defeats a rule based only on the shared pattern. It does not exclude a better predictor.

The original spare retry comparison with known delay gained 68.98 points. Removing one seed pair changed that to −6.72. With three unknown delays it gained 8.04 before that removal. On a new 128-pair test of the three-delay rule, 681 spare launches occurred in 6,144 histories. Productive counts rose in 10, fell in 8 and tied in 6,126, including cases without a spare launch. The total fell by **101 productive returns and 121.92 points**. The original 115100 and 135157 cases were development examples. See the [fresh matched table](pilot/fresh.csv).

## The rule and its price

For a heard contact at tick $t$, retain each possible one-way delay $d$ only if there was an eligible lower opening at $t-2d$. Before the start, all openings are absent. If $O$ is that history, the surviving set evolves as

$$M_0=\{18,19,20\},\qquad M_{j+1}=M_j\cap\{d:t_j\ge 2d,\ O(t_j-2d)=1\}.$$

For a strictly reply-only partner at fixed $d$, every received reply must pass this test at its true delay, provided the same eligibility history also applies to recordings. Hence that pin survives by induction. The test uses what **could** have launched. A replay can contain an earlier launch the current clock withheld. No answer is inferred from silence alone. An empty set contradicts the specified reply-only model. Remote intention, live transmission, identity and the value of a new launch are separate questions.

A, B and C are assigned to 18, 19 and 20. The incoming letter does not choose which pin is erased. For 115100, eligibility at 427 and 423 leaves A and C. At 757 only 719 was eligible. B had already been eliminated by the absence of 425, so the surviving set becomes empty.

* The three persistent marks need three bits plus past eligibility. A 20-bit register sampled every other tick suffices on the fixed lower parity. The direct tick representation here used 40 bits. The old 15-tick tail alone is too short.
* Three relative counter positions in the existing seven auxiliary triads can carry the marks. A writer advances selected counters by four. Repeated evidence never toggles an excluded pin back. The marks matched the digital calculation across 12,288 histories and 1,119,061 observed contacts. All 384 separate protection and undo checks survived 4,096 disconnected updates. Writing consumes three previously unused counter relationships and still needs a controller. Faults can silently change a word.
* On a separate native TORMENT preparation, encoding three signs as radii in proportion 1, 2, 3 preserved eight distinguishable common bearings in 128/128 clean trials after 4,096 updates. Changing one channel late gave 0/384 intended edits. A coordinated turn gave 64/64 transitions, using a known reference and affecting absolute orientation. These trials did not establish independent native pin memories. [Storage details and failures](pins/README.md).

## Closed-loop test with the delay hidden

[Actor and simulator](closed.mjs) · [Outcomes](closed.csv) · [Individual histories](closed-rows.csv) · [Fitted counts](closed-fit.csv) · [Paired uncertainty](comparisons.csv)

At each contact the actor reads the three counter differences, intersects the surviving possibilities and writes only changes. The register advances with the local turns. The digital shadow checks correspondence. No full auxiliary oscillator replay is needed at each decision. Physical retention was checked separately. Neither the true delay nor the playback flag enters this actor.

Ordinary launches continue within 24 ticks of a contact. Otherwise a quiet decision is offered at the first eligible opening at least 48 ticks after the preceding offer. Taking or declining it starts the same timer. The learner listens at **all three** possible return times, 36, 38 and 40 ticks later, even if no pure reply explanation remains. Any local contact there gives $y=+1$, otherwise $y=-1$. Its expectation updates by $x\leftarrow(7x+y)/8$. A surprise occurs when the old $xy<-0.20$ with the NGI 10 numerical tolerance. A non-surprise resets the count and the standard study rule resets it on reaching four. Occasional spontaneous or recorded contacts can also satisfy this learning target.

On 149,891 randomized offers from lower seeds 75100–75227, half-probability choices produced 74,736 sends. For each local state the controller estimates the difference in contact rates after sending and skipping. Each rate uses two added successes in four added trials. It requires at least 24 actual observations of each action or backs off to a coarser table. It buys an attempt for estimated lift above 0.03. This compares the contact proxy to a price in reversal points. The proxy is an explicit design choice. The full table uses phase modulo 12, the eight possible masks, five expectation magnitude bins and three surprise groups. Backoff removes surprise, then magnitude, then the mask. The no-pin control learns without any mask keys. Training and test use disjoint preparations. The shared training trajectories also serve the known-delay study, with different feedback windows.

The frozen test used lower seeds 205100–205227, each paired with its upper seed 10,000 higher. Per pair there are two parities, two calendars, two initial live or playback modes, two partner conventions and three delays. A paired calendar makes the upper opportunity parity compatible with the flight. The alternative calendar is generated independently of the lower scheduling choices. Both share the same tick grid. Each row covers 6,144 histories.

| Policy | Quiet retries | Productive returns | Net points |
|---|---:|---:|---:|
| Recent contact only | 0 | 132,210 | 119,721.68 |
| Every 48 ticks when eligible and quiet | 146,584 | 139,404 | 122,160.36 |
| Same until all three pins are excluded | 134,489 | 139,265 | **122,383.55** |
| Learned timing alone | 0 | 132,210 | 119,721.68 |
| Timing and pins | 4,548 | 132,717 | 120,076.10 |
| Add strength of expectation | 11,391 | 132,886 | 120,008.15 |
| Add surprise count | 11,816 | 133,013 | 120,122.26 |
| Strength and surprise without pin readings | 5,945 | 132,407 | 119,725.25 |

The full learner excluded every fixed reply explanation in 951 histories. In 655 of those 951 histories it tried again, spending 2,853 retries in total after exclusion. Its marks were never reset. The net benefit of the pin readings over the learner without them was **+610.44 paired and −213.43 independently scheduled**, for +397.01 combined. Only 59 of 128 pairs improved in aggregate. The exploratory 95% paired bootstrap interval for the combined difference is −343.75 to +1,137.11 points. Resampling drew 128 whole pairs with replacement 10,000 times. These repeated conditions share seeds. This interval describes the particular simulations and training fit. It cannot establish an advantage across unseen protocols.

Adding the count to the strength learner earned 114.11 points here. Removing its best pair reversed the sign. Against suspending after elimination, the full learner lost 2,261.29 points, with an interval of −3,657.81 to −898.20. Its 548,995 contact reads and 28,554 counter assignments including initialization are also unpriced. Baseline rows in the closed table record zero for uninstrumented costs. The [storage comparison](pins/README.md) measures them separately.

## When the flight time is known

A separate learner was trained on contacts at the single due tick. On 128 held-out pairs starting at 155100, it recommended retries that produced direct productive reversals on 206 of 5,112 randomized sends, versus 710 of 69,123 where it recommended skipping. This is useful discrimination. The learned policy still lost 694.60 points to 48-tick retries at the original price. It saved 139,632 retries, so repricing the recorded actions reverses their ordering around 0.02497 per retry. Other controls can still lead. Including the randomized learning period gave it 73.05 points over regular retries and 1,584.69 fewer than permanent suspension after an impossible contact. [Matched spending, confidence-only comparison and accounting](judgment/README.md).

## Broken timing assumptions and renewed doubt

[Study](stress.mjs) · [156 conditions](conditions.csv) · [212,992 histories](sessions.csv) · [First false deductions](failures.csv)

This extension uses only the independently generated upper calendar on pairs starting at 175100. These are also the fresh spare-test pairs. It checks 6,144 shared-schedule histories against the pilot exactly. The persistent three-pin test made the following false declarations when only replies were possible.

| Source | False declarations | More cautious test |
|---|---:|---:|
| Fixed delay, shared openings | 0 / 1,536 | 0 |
| Varying delay on separate legs | 1 / 512 | 0 |
| Two extra ticks held in transit | 0 / 1,536 | 0 |
| Another lower schedule, same parity | 16 / 1,536 | 0 by abstaining |
| Another lower schedule, opposite parity | 0 / 1,536 | 0 by abstaining |

The cautious test checks each contact against all possible round trips 36, 38, 40, 42 separately. Odd total lags are unobservable under fixed receive parity. It is told when an unrelated donor is possible and then never declares. A changed delay invalidates lifelong intersection across contacts. The varying schedule advances through 18, 19, 20, 19 every 150 ticks with seed-dependent starting index, using the delay at each leg's departure. If return arrivals coincide, the earlier departure owns the observation. A foreign donor uses seed plus 20,000. Its opposite-parity reply traffic can miss the listener entirely. The held-return sample has no false alarms, even though a 42-tick return falls outside the original support.

An additional passive doubt rule starts at $x=1$ on sufficient evidence. After more than 42 ticks without a launch it opens a 48-tick listening window if currently silent. A heard contact scores +1, an uninterrupted silent window scores −1 and a launch cancels the pending check. With the same smoothing and surprise threshold, retries resume for $x\le0.32$ or two or more surprises. This variant retains count four until the next update. The pinDoubt variant leaves the pin memory untouched. It is separate from the trained rules. When the partner switched from initiating to reply-only at tick 900, pinDoubt gained **221 productive returns** over permanent suspension, yet cost **5.76 net points** more overall. The reverse change triggered no additional retries in that comparison.

In the same switch to reply-only, the frozen known-delay learner earned 5,992.46 points against 5,233.07 for pin suspension and 5,858.70 for recent contact alone. On the reverse switch it earned 7,424.32 against 6,821.56 and 7,415.35. Scores are per 1,536 histories. The learner used a nominal 19 under drift. The separate assume19 control uses 19 throughout. Their incompatible-contact clues are temporary features, never declarations. The evidence file uses D = varies for the drift schedule. The after column marks a first exclusion from tick 900 onward. afterEffects counts all productive returns from that tick onward. reconsider counts extra attempts after exclusion.

## Interpretation and next test

Keep the three-pin result as evidence about a fixed model. Allow the economic decision to change while that evidence stays intact. Keep simple suspension as the benchmark at this price. The main unresolved learning problem is that a local contact is only a proxy for the long-run value of acting.

A useful follow-up would randomize one reopening, then withhold further discretionary retries for matched windows of 40, 120 and 480 ticks. Compare the resulting local pin sequence and verified reversals, with grader-only long-run returns kept separate. Test whether the clock can first learn which timing regime it is in. Preserve a reply-only control, an unrelated donor, equal-spending schedules and entirely new pairs. Treat 115100, 135157, 175132 and 175210 as diagnostics from now on.

## Verification

[PinLogic.lean](../../lean/TriOctagon/PinLogic.lean) checks nine small statements, including survival of a real reply time, the two-contact contradiction, its varying-delay counterexample, modulo-counter invariance and the eight distinct signed directions. These proofs cover finite logic and algebra. They do not certify dynamics, statistical generalization or policy performance.

The numerical evidence was regenerated from source blocks extracted into a clean copy of the published dependencies, using the same 2,176 original prepared trajectories and 256 further preparations for the hidden-delay test. All 36 CSV, compressed CSV and JSON outputs matched byte for byte. Pilot replication also compared the original and import-safe programs on the same data. The viewer works offline and is tested at desktop and mobile widths. This study leaves the native kernel and Lab unchanged.

## Reproduction

From this directory, use a Conda-enabled Command Prompt with Node 24.24. Run the following for a complete reproduction. The pilot regenerates eleven tables and the forecast helper in place. Other commands compare with the archived tables by default. To regenerate those, add `--write` to each command that produces tables.

~~~cmd
conda activate torment
set "SAMPLES=%TEMP%\ngi25-%RANDOM%-%RANDOM%"
python -B pilot\setup25.py "%SAMPLES%"
python -B fresh.py "%SAMPLES%"
cd pilot
node decide.mjs "%SAMPLES%"
node audit.mjs "%SAMPLES%"
node recurrence.mjs "%SAMPLES%"
node fresh.mjs "%SAMPLES%"
cd ..
node judgment\judge.mjs "%SAMPLES%"
node judgment\check-adapter.mjs "%SAMPLES%"
node stress.mjs "%SAMPLES%"
node closed.mjs ..\.. "%SAMPLES%"
cd pins
node store.mjs ..\..\..
node packed.mjs ..\..\.. "%SAMPLES%"
python -B native.py
python -B bearing.py
python -B edit.py
cd ..
node build.mjs
cd ..\..\lean
lake env lean TriOctagon\PinLogic.lean
~~~
