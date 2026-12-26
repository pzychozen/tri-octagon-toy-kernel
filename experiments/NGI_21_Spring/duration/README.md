# NGI 21 · Can one spring carry a clock reading?

**Yes, under timing assumptions.** A single NGI 07 sweep can communicate the sending clock’s 15-slot reading through the 042 spring. A fixed-scale alternative reserves a single opening at a particular clock position. The latter was faster. Both require an explicit sender action, a clear spring at the receiver, and known latency or some means of resolving it. No pole, pin ledger, payload, sender ID, transmitted start marker or separate bit link reaches the reader.

These are new protocols on an isolated copy of the two 042 states. The 047 replay only supplies scheduling opportunities to the fixed-scale arm. Neither clock learns a route or identifies an origin here. Synchronization means estimating the relative integer display offset. We never adjust the underlying oscillators.

## One duration word

Let A and B have arbitrary origins and equal rates, advancing one slot modulo 15 per 042 update. Let Δ = B(t) − A(t) modulo 15. A starts one uniform 60° sweep at an unknown instant P after 4–36 silent updates. Its slot at P is j. We borrow the NGI 07 width encoder with four bits and spacing two, feeding it the new input πj/30. The sixteenth value is unused. This gives N = 35 samples, C = 2(j+1) open samples and one controlled inner scale between 0.839963 and 0.949136. All 1,575 finite panel samples (15 labels × 35 ticks × 3 panels) agreed with the analytic supports. An active rim had two finite crossings.

With sweep sample angle 60°(n + 0.23)/35, open samples run from n = 17 − j through n = 18 + j. The first subsequent closed sample is n = 19 + j. Neither direction nor input is inferred from a receiver-visible scale. The sensor reconstructs contact from the NGI 07 velocity residual

    E = v_next − 0.8 v − 0.05 z_next + 0.30(h − h*)

The 042 spring-only step gives E = −0.10(h − h*)G(h_A) during contact and zero otherwise. Clamped Z dynamics keep both accumulators at zero throughout. In delayed trials the experiment buffers the product of the contact mask and sender proximity G for d ticks, then applies it to the receiver’s current displacement. This delayed spring is an explicit extension. At zero delay the experiment imports the original step unchanged.

The reader arms after a closed sample. It counts consecutive high residuals (|E| > 0.0003718742, NGI 19 calibration) and timestamps the first falling sample F on its own display. It rejects odd widths or counts outside 2–30. Valid counts give

    j = C/2 − 1
    Δ + d = B(F) − (18 + C/2) − j   mod 15

Subtract a known d. The first decision takes 20–34 receiver updates from observed onset of the sweep inclusive. The source reserves the full 35 updates. A hidden starting time is harmless if B sees quiet before the pulse. Starting to monitor inside the pulse loses it. The mechanism assumes no other activity on the spring, no competing packets, correct calibration, and almost exact force sampling. Each residual reads h, v and the next v with independent Gaussian error of standard deviation 10⁻⁹ unless specified. It assumes a known local z drive. An exact zero receiver displacement can hide a real contact. A fixed scale of 0.84 throughout the 35-tick sweep emits the same count 2 for every label.

| Trial | Correct | Wrong | Declined |
|---|---:|---:|---:|
| All 15 × 15 starting slot pairs, zero delay | 225 | 0 | 0 |
| Sender advances an extra slot after choosing its symbol | 0 | 225 | 0 |
| Begin monitoring one tick inside the high run | 0 | 0 | 225 |
| Block spring | 0 | 0 | 225 |
| Hold scale fixed, keep interpreting duration | 15 | 210 | 0 |
| Existing alternating 047 lower mask, use duration reader | 0 | 0 | 225 |
| Measurement noise 10⁻⁴ | 191 | 0 | 34 |
| Measurement noise 10⁻³ | 6 | 97 | 122 |
| Delays 0–14, interpreted as zero | 225 | 3,150 | 0 |
| Same trials with known delay | 3,375 | 0 | 0 |

The clean 225 trials cost 3,600 open updates and 10,610 residual readings including the listening prefix. These are 225 combinations drawn from 64 reused settled preparation pairs. The stress arms are paired replays. The angular step for a duration sweep is 60°/35 instead of the usual 30° per tick. Physical actuator work and the cost of controlling the scale are unmeasured.

## Unknown delay

A single pulse reveals only Δ + d. Distinct offsets and delays can have the same observation. For an unknown symmetric delay the listener replies through the spring in the opposite direction. After the first valid read B can determine when its observed 35-tick sweep ends. It starts its own sweep exactly then and encodes its own current slot. This is an explicit reversal of which state drives the contact. No signal other than the original spring coefficient passes between them. The experiment reserves the line for two sweeps.

A uses its own elapsed updates since P to locate the beginning of the returning sweep, giving N + d_AB + d_BA. If both delays are equal their sum determines d_BA. The returned word gives B’s slot at reply start. Subtract A’s slot at observed reply start and add d_BA to recover Δ. This makes the estimated offset available at **A**. It does not tell B which adjustment A made.

| Two sweeps | Correct | Wrong | Declined |
|---|---:|---:|---:|
| Equal unknown delays, 0–14 ticks | 3,375 | 0 | 0 |
| All ordered delay pairs, assume equality and reject odd totals | 225 | 1,470 | 1,680 |
| Same delay pairs, accept only a unique admissible return delay | 30 | 0 | 3,345 |

For sum m the admissible d_BA range is max(0,m−14) through min(14,m). Only sums 0 and 28 are unique. Each ordered pair was tested with 15 preparations. The symmetric design reserved at most 98 updates from P. The latest decoded reply used 97, including the first update. There were 108,000 spring-enabled updates across the symmetric trials. The reader never received a hidden onset timestamp. The scripts use simulation indices for elapsed-time arithmetic and to stop each trial.

## Spend timing instead of duration

Preserve the 047 settings at 30° start and offset, scale 0.84, twelve samples per turn. Lower openings occur on even ticks, upper on odd. If A reserves the spring only when its display says zero and the lower gate opens, such an opportunity recurs every 30 ticks because 15 is odd. Either end reduces the maximum wait from 29 to 14. Under zero delay the first detected high sample gives B’s instantaneous slot, which equals Δ. The information now rides on **when** the sender chooses to enable the spring.

Test all 15 sender offsets per fresh 047 preparation (25100–25227), varied receiver zeros, initial requests between ticks 1 and 30 unknown to the listener, and a fixed horizon through tick 147. The pure-mask trials need no recorded Z. The other trials add the actual 047 source or contact condition. These are scheduling restrictions on the extra spring switch. The observer does not feed the marker back into 047.

| Required opportunity | Correct | Wrong | Declined |
|---|---:|---:|---:|
| Lower opening | 1,920 | 0 | 0 |
| Either opening | 1,920 | 0 | 0 |
| Lower launch | 1,919 | 0 | 1 |
| Either launch | 1,919 | 0 | 1 |
| Lower eligible arrival | 42 | 0 | 1,878 |
| Either eligible arrival | 1,653 | 0 | 267 |
| Ordinary spring pulse at first lower opening after request, any sender slot | 133 | 1,787 | 0 |
| Spring unreserved on every lower opening | 128 | 1,792 | 0 |
| Marker actuated one tick late | 0 | 1,920 | 0 |
| Block spring | 0 | 0 | 1,920 |

The lower-only pulse needed 59,070 monitored updates across 1,920 trials. Using either gate needed 44,955. The duration and scheduling tests use different request times. A very short pulse is useful only if that line has no other events. At the opposite extreme, ordinary lower openings without a connection to the arbitrary display zero cannot identify it. Nothing here implies that 047 activates its spring automatically.

## Replay

From this directory in a Conda-enabled Command Prompt, with SAMPLES pointing to the NGI 21 binary recordings, use

~~~cmd
conda activate torment
node duration.mjs
node marker.mjs "%SAMPLES%"
~~~

Append --write to regenerate. The first script needs no trajectory data. The second uses seeds 25100–25227. Their support files are the existing NGI 07 gate modules, NGI 18 observer and 043 geometry in the public checkout.

[Duration code](duration.mjs) · [Counts](outcomes.csv) · [Scale settings](pulse.csv) · [Symmetric reply trace](witness.csv) · [Timing code](marker.mjs) · [Timing counts](summary.csv) · [Per-trial data](marker.csv)
