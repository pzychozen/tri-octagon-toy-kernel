# Does local verification change a useful choice?

**Sometimes. A temporary shift made the certificate useful in a few carefully matched histories.** In the stricter comparison a simple hold still earned more across the entire matched group. The timing intervention was developed after the permanent shift failed, so the findings are exploratory.

## A concrete decision

Lower 55205 began at tick 240, with a 20-tick flight and its gate on even ticks. Two histories gave exactly the same local launch opportunities, three early contacts and eight scored contacts. Only the hidden upper preparation changed. The reader sees a local certificate flag. A zero flag means no certificate was observed.

| Upper seed, grading only | Past returning reversals | Local certificates | Decision | Next effects if held | Next effects if pulsed |
|---|---:|---:|---|---:|---:|
| 65126 | 0 | 0 | Pulse | 0 | 12 |
| 65138 | 4 | 1 | Hold | 12 | 8 |

The pulse changes gate parity for 12 ticks and then restores it. At 0.25 per movement it costs 0.5. The learned choices earned 23.5 combined points. Masking the flag made both pulse, earning 19. Both holding earned 12. [Tick replay](extra_pulse_example.csv) gives the old launch target, present arrival and confirmation before the grading columns. −1 means absent. The first 120 ticks of each preparation appear once, followed by alternative continuations of the same state. Scoring begins 48 ticks into each block. The pulse has ended by then. The last flight directly launched during the pulse has also arrived. Pole changes and their consequences can propagate through further flights.

## What survived the controls

The initial held-out test comprised 409,600 choices. The score counts lower arrivals whose intermediate meeting flipped the upper pole, minus the cost of lower movements. A pin certificate is a locally available subset of these events. An effect does not establish message delivery or comprehension.

| Rule | Effects | Lower moves | Net | Actions different from full |
|---|---:|---:|---:|---:|
| Learned pulse | 287,080 | 40,288 | 277,008 | 0 |
| Same map, certificate hidden | 249,432 | 90,154 | 226,893.5 | 24,933 |
| Same map, matched shuffle | 286,886 | 40,288 | 276,814 | 106 |
| Contact trained | 163,004 | 0 | 163,004 | 20,144 |
| Pulse on silence | 163,421 | 696,164 | −10,620 | 368,226 |

**Masking exaggerates the signal's unique contribution.** Within exact contact-count groups for the same lower trace, window, delay and gate, the flag usually had no variation. Shuffling cost just 194 points. Training from proofs with the flag excluded reproduced the masked choices. The full rule beat holding by 79,485.5 and 34,776 at delays 18 and 19, but lost 730.5 at delay 20. The shift that lasted the whole next block never used verification. Its contact-trained policy earned 265,565.5 against 163,344.25 for proof training.

For the targeted comparison, group histories by the exact lower trajectory, block, gate, delay, price and positive contact count during the 72 scored ticks. Within each group, pair upper partners in generation order without replacement, one with zero previous scored return effects and the other with at least one. These grading labels never enter the learner. The strict check independently rematches with equal early contact counts too. The two groups overlap.

| Matched sample | Pairs | Pairs with different proof flags | Full | Masked | Shuffle | Hold |
|---|---:|---:|---:|---:|---:|---:|
| Initial | 610 | 11 | 1,184.5 | 1,128 | 1,130.5 | 1,270 |
| Initial, strict | 268 | 0 | 404 | 404 | 404 | 467 |
| Additional | 1,291 | 11 | 2,577.5 | 2,511 | 2,535.5 | 2,760 |
| Additional, strict | 586 | 2 | 1,087 | 1,078 | 1,087 | 1,212 |

Ten of the initial eleven differences involved upper 65108. The additional run kept the fitted map, changed the pairings and excluded that upper seed. It reused the same seed pool. In the two strict differences both masked decisions lost 4.5 points each. The random shuffle kept both flags in place. Swapping every pair instead lost 20 points. Two witnesses are weak evidence for generalization. The full policy also pulses without a certificate in many histories where moving is a mistake.

## Protocol

* Routing uses 047 Exchange with the actual alternating masks, Z pins, 82° reach, local pole reversal at a meeting and post-flip destinations. A new external upper schedule alternates parity every 12 ticks to offer both timings. Its movements are common to both choices and excluded from the lower score. There is no new coupling. Delay is symmetric and known to the certificate reader. Exposure, timing, launch and arrival records are exact.
* Each 240-tick trial begins with empty traffic and positive poles on unchanged recordings. Use 20 successive nonoverlapping windows per recording, both lower gate parities. The lower gate holds during the first 120 ticks. The last 72 supply three prior-contact bins (0, 1–3, 4+), the sign of open minus closed local Z opportunities and a flag for at least one pin confirmation. The reader compares pre-event signs recovered from the old target and current destination up to two ticks apart and clears on an unobserved possible flip. Both the confirmed return and its certificate must fall inside the scored interval. The code checks every issued certificate against the separate grader.
* Training uses 128 lower seeds starting at 15100, upper seeds starting at 25100 and delay 15. For lower index i, upper index is (i + 29v) mod 128, v from 0 through 15. For each of 81,920 trials choose one randomized action, earn local confirmed returns or contacts minus movement price, then freeze the higher sample mean per context with at least 20 examples per action. Ties and missing data hold. No alternative training payoff is calculated. The pulse map selected movement only for at least four contacts, open-side advantage and no certificate.
* Evaluate both continuations solely for scoring frozen policies on lower and upper bases 55100 and 65100 at delays 16–20. Additional evaluation uses v from 16 through 47 excluding upper 65108, giving 812,800 choices. The held-out recordings, windows and delays recur across observations. Pooled scores are descriptive. The shuffle permutes flags inside exact contact strata or flips a coin per selected pair. Exchange reverses stratum order or forces pair exchange. The classifier sees no true reversal, seed, trial identity, hidden upper phase, future reward or label. All maps and buffers are external to the native kernel.

## Reproduction

Run from a Conda-enabled Command Prompt with Node 24.2+ in this directory. The first Python command can be omitted when the NGI 24 replay recordings already exist. The Node commands compare all saved tables by default. Append `--write` to regenerate.

~~~cmd
conda activate torment
set "SAMPLES=%TEMP%\ngi24-%RANDOM%"
python -B ..\pilot\prepare24.py "%SAMPLES%"
node agency.mjs "%SAMPLES%" step
node agency.mjs "%SAMPLES%" pulse
node agency.mjs "%SAMPLES%" pulse --extra
~~~

[Code](agency.mjs) · [Permanent step](results.csv) · [Pulse](pulse_results.csv) · [Fitted actions](pulse_maps.csv) · [Matched pairs](pulse_matches.csv) · [Sensitivity run](extra_pulse_results.csv) · [Extra pairs](extra_pulse_matches.csv)
