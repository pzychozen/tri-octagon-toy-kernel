# Can the 042 spring carry the wake signal?

**Yes, with an explicit on/off switch and synchronized monitoring.** The outer listener detected all 1,547 genuine contact pulses in the quiet-background trial. It read only its own motion and local drive to make this decision. The signal says that the inner comparison passed. It gives no guarantee about the source or future availability of the data.

## Mechanism

Use the same eligible arrivals, upper cycling schedule and controls as [the ideal alarm](README.md). Add two evolving Research 042 portal states to each replay. Prepare A and B separately with independent bearing and counter draws, settled in Z mode with the two accumulators clamped to zero. Each seed reuses its preparation across paired alternatives. The original 047 recording drives eligibility and payloads. Portal states advance throughout one scenario, with no reset between messages.

A positive scheduled comparison enables the existing NGI 07 one-way spring for that update only. The switch is an added encoding rule. A transmits no separate wake flag to B. B samples a local residual at its scheduled slot even if there was no eligible packet. With the original spring target h* and sender proximity G,

`r = v_B(t+1) − 0.8 v_B(t) − 0.05 z_B(t+1) + 0.30 (h_B(t) − h*)`

equals zero without spring contact and `−0.10 (h_B(t) − h*) G(h_A(t))` with contact. If B sits exactly at target the two cases are indistinguishable. The code imports the original link and residual functions. Gain coupling stays off.

A suppresses further checks for 24 ticks after transmitting. B opens its own 24-tick listening interval starting on the next tick after detection. These timers are separate and can disagree. Only B can accept subsequent content. No trigger packet is forwarded. A still needs the assumed access to the eligible payload comparison described in the first test. Both know the slot calendar. One Lab sample corresponds to one portal step by design.

## Calibration and controls

Use independent Gaussian measurement errors on old position, old velocity and next velocity. B knows its local Z drive exactly. At the NGI 13 noise level σ = 10⁻⁹, 144 separate calibration pairs spanning all 12 × 12 counter combinations each took one pulsed step and one unpulsed step from the same preparation. The largest null absolute residual was 5.03 × 10⁻⁹ and the smallest pulsed residual was 0.0007437433. Freeze their midpoint 0.0003718742 for all tests.

With the contact held on, ±1% changes to A's oscillator amplitudes before that step gave identical complete B states on all 144 pairs. The spring uses A's pre-step height. This rules out a same-update amplitude-only alarm for this readout. A later response to a sustained change is a different experiment.

## Results

98 qualifying fresh calendars, 4,704 overlapping four-contact episodes per background and 2,685 useful episodes. The table uses genuine bursts surrounded by empty payloads. Missed bits count commands with no coincident detection, including a busy listener. Spurious alarms have no coincident command.

| Condition | Missed bits / 1,547 | Spurious | Outer bursts found / 2,685 |
|---|---:|---:|---:|
| σ = 10⁻⁹ | 0 | 0 | 1,150 |
| σ = 10⁻⁸ | 0 | 0 | 1,150 |
| σ = 10⁻⁴ | 10 | 489 | 1,167 |
| σ = 10⁻³ | 991 | 42,761 | 2,523 |
| Spring blocked, σ = 10⁻⁹ | 1,547 | 0 | 0 |
| Listener one tick late, σ = 10⁻⁹ | 1,547 | 0 | 0 |

At baseline, 1,138 useful bursts never triggered A, and 397 triggered B with no later genuine hit. Mean time to a genuine wake was 7.42 ticks, conditional on waking. Mean time to the first outer hit was 8.58 ticks, conditional on a hit. High noise kept the outer clock awake for long periods. At σ = 10⁻³ even pure silence caused 909 alarms across 98 replays.

Pure silence at baseline gave zero alarms. Pure neighbouring-seed traffic caused 349 unwanted wakes on all 98 calendars despite zero transmission errors. In mixed traffic 15,679 of 16,776 alarms came from foreign packets. The spring faithfully carried the reader's mistakes.

For seed 8166, the separate lower-slot-3 witness transmitted at ticks 162 and 198. B began listening at 163 and 199. It accepted 174 and 186. Both blocked and one-tick-late controls missed the burst.

## Price and reproduction

Baseline quiet-background bursts used 1,341,168 paired portal updates, 46,332 inner content checks, 1,547 spring pulses, 109,113 outer residual measurements, 36,582 awake ticks and 9,611 outer content checks. Each residual needs three noisy readings and a local drive value. The outer clock continues to evolve and monitor even while nominally asleep. Charging one unit per content check, pulse and residual gives 166,603 units before pricing preparation, clocking, timers, ongoing state updates or eligibility checks. The direct periodic control used 46,944 content checks and 111,168 scheduled polls. No physical energy saving follows from these counts.

Run `node spring.mjs "%SAMPLES%"` after activating torment in Command Prompt from this folder. The script requires the NGI 07 spring, local toy-kernel checkout, NGI 18 observer and the previous results.csv. It verifies spring.csv and spring8166.csv and compares aggregate outcomes with the ideal alarm. Use `--write` to regenerate only the spring CSVs. No changes to the native kernel, older experiments or Lab.
