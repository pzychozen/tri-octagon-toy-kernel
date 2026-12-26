# NGI 13 · Can B find its own registration?

**Yes, given a stable relationship between the NGI 09 cube labels and the NGI 13 shell labels.** One six-pulse introduction let B identify the starting sector and direction for every tested teacher. The three subsequent durations alone admitted three indistinguishable choices of orientation. The experiment uses a single spring for both transmissions.

[Fresh teachers](fresh.json) · [All fresh replays](fresh.csv) · [Controls](results.json) · [Stress records](trials.csv) · [NGI 09 evidence](../../NGI_09_20261225/six/README.md)

## What B heard

I reused [the six-opening implementation](../../NGI_09_20261225/six/six.mjs). The first three windows use a local phase φ at modulation depth 0.75. The second three use 2φ + 30° at depth 0.375. In the primary trial φ was independent of the learned preference. The listener received only six measured lengths. It tried the twelve possible starts and directions and required a unique fit. No angular position, rotation sense, sector label, teacher coefficient or reward entered the [receiver](receiver.mjs).

The preamble occupies 960 ticks including the original reserve. One timing turn takes 360 ticks. The same prepared A and B continue evolving during both intervals. The [spring](../../NGI_07_20261225/gate/spring.mjs) acts in one direction with gain off and accumulators clamped at zero. The receiver detects contact when the magnitude of its local velocity residual exceeds 10⁻⁸. The transmitter switches from the original arc test to the union of the three NGI 13 empty-ball openings at the agreed frame boundary.

**Added alignment rule.** Both instruments register their positive angular order and zero to one common shaft. If the introduction starts in sector k, the timing turn starts at 60°k in positive motion or 60°(k+1) in reverse. One complete introductory turn brings the shaft back to that cut, and the remaining reserve holds it closed. The cube and shell are different geometric objects. This switch and the stable registration between them are explicit additions. An unknown discrete sector is allowed. An arbitrary clipped start or unknown change of wiring is outside the clean protocol.

The 042 observer continued on the same cells. One sender pair and one receiver pair were used for NGI 09. The data readout uses only B's first cell. During storage that cell serves as reference for two added triads. The 4,096-tick hold runs only those three local cells, with A removed. The setup uses 5,416 elapsed ticks including observation and hold, plus 384 setup ticks per initially settled cell (128 in [make](../../NGI_05_20261225/continuous/receiver.mjs#L58) and 256 more in [prepare](../../NGI_09_20261225/six/six.mjs#L24)). [The mirror module](../../../notebook/TriOcta_Lab/web/portal-mirror.js#L49) initializes four reusable bases at 3,500 updates each once per process. The choice of initial φ and the write of the two storage phases are explicit operations. No permission gate or handshaking is implied.

## Why the listening boundary matters

For O3, O10 and O0 against I1 the windows repeat 120° apart. Their first interval is approximately 50.75° to 101.01°, with clearance factor 0.885. Starting at 60°, 180° or 300° splits one opening across both ends of the 360-tick record. The receiver finds rising edges **on a circle** and counts to the next falling edge, joining the two fragments. This occurred in 3,072 of the 6,144 NGI 12 checks. Simply accepting the first observed run as O3 would lose its identity.

After ordering the rising edges from the inferred cut, B applies the three-duration inverse and projects the two coefficients onto the radius-0.75 disk. Each ideal pulse count can be off by at most one tick under fixed timing. The largest resultant of three errors in [−1,1] on unit directions 120° apart is two. Thus for angular width W in radians the admissible coefficient error is

    ε = 4π / (3 × 360 × sin(W/2)) ≈ 0.0273953.

Projection cannot increase distance to an admissible original vector. The listener rejects a raw norm above 0.75 + ε, a total count discrepancy above three, a missing run, or any predicted edge displaced by more than four ticks. The edge bound is 0.5 + 360 × 2ε/(2π) ≈ 3.64 ticks, using that the distance between two unit directions is at most two. Offsets and drift outside these premises can fool this check.

## Fresh, independently trained teachers

[Fresh test code](fresh.mjs) reads the 192 contact-trained teachers in [the local bank](../teachers.csv) and tests each at all twelve starts and spin senses. The demand rows and teacher vector are available to the external grader. B observes only the spring. These are 192 training histories, each replayed twelve times.

| Measurement | Result |
|---|---:|
| Correct sector and spin | 2,304 / 2,304 |
| Within coefficient bound after disconnection | 2,304 / 2,304 |
| Important secondary route ranked above minor route | 2,304 / 2,304 |
| Same longest opening as teacher | 2,279 / 2,304 |
| Physical demand favorite actually longest, teacher | 1,428 / 2,304 |
| Physical demand favorite actually longest, B | 1,437 / 2,304 |
| Maximum storage drift from clipped copy | 1.99 × 10⁻¹⁵ |
| Mean weighted contact, teacher | 18.0502% |
| Mean weighted contact, registered copy | 18.0404% |
| Mean weighted contact, self-registered copy | 18.0392% |

The two most requested routes have near-equal demand. Quantized timing can reverse a close first-place ordering. These are contact scores. Fresh message decoding and its cost are separate tests.

## Why three pulses cannot replace the introduction

Rotate the start angle and coefficient vector by 120° together. The angular speed at every elapsed time is then the same as before at the corresponding position, while the three openings simply cycle their identities. Their union, and therefore every local spring observation, remains identical. This gives at least three physically different requests that produce the same observation. The clean decoder found exactly three candidate fits for every timing-only record in both banks.

The [control study](experiment.mjs) tested all 512 NGI 12 motions, cycling the preferred location by preparation index, at all twelve orders. The introduction resolved all 6,144 cases. The maximum coefficient error was 0.02095. For all 12,288 rotated alternatives the 360 gate decisions agreed bit for bit. Guessing the first rising edge was O3 and following the inferred longest run recovered the intended favorite in 2,048 of 6,144. The code checked 699,840 individual eligibility decisions against the 37 sites in the first three preparations of each condition. It found zero residual classification errors over 3,974,400 payload ticks. The stress tests used 24 of the 512 motions across twelve orders each. These results measure the observer before long storage.

| Disturbance | Accepted within ε | Refused | Accepted outside ε |
|---|---:|---:|---:|
| Plain repeated introduction | 0 | 288 | 0 |
| Fixed introductory period −5% | 288 | 0 | 0 |
| Fixed introductory period +5% | 288 | 0 | 0 |
| Introductory period drifts −5% to +5% | 123 | 165 | 0 |
| Remove one introductory pulse | 0 | 288 | 0 |
| Shift one sector halfway through introduction | 0 | 282 | 6 |
| Remove one data pulse | 0 | 288 | 0 |
| Warp data fraction x to x + 0.05x(1−x) | 60 | 105 | 123 |
| Shift data launch by 5° | 108 | 180 | 0 |
| Shift data launch by 60° or reverse spin after introduction | 0 | 288 each | 0 |
| Shift data launch by 120° | 0 | 0 | 288 |

**The 120° failure is real.** Changing the relationship between the two bursts by exactly one material sector permutes the inferred preferences without disturbing their consistency. A separate marker control sets the introductory φ equal to the preference direction. It refuses low magnitude or a direction discrepancy exceeding the NGI 09 angular bound plus arcsin(ε / decoded magnitude). This accepted 288/288 clean trials and refused 288/288 slips by 120°. The price is that the introduction now also transmits part of the preference. An actuator misregistered by 120° after both reads was still wrong in all 288 trials. Neither code can infer absolute physical wiring from internal consistency alone.

## Reproduce

Run from this directory in a Conda-enabled Command Prompt, after the parent study has produced its teacher bank.

~~~cmd
conda activate torment
node experiment.mjs
set NGI13_VERIFY=1
node fresh.mjs
~~~

The first script compares saved controls by default. Setting ORIENT13_SAVE to 1 instead regenerates those local outputs. The second uses the parent verification convention. The earlier studies, Lab and kernel are read only.
