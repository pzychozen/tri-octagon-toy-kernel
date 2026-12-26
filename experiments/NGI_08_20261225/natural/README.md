# NGI 08 · How long can two faces keep a fixed gate conducting?

**The contact can stay fixed. A rotating comparison of the existing inner panel powers determines how much of that contact carries force.** No command to resize the shell, no target count and no calculation of the opening angle enter the forward sender. The new operation is a phase-sensitive shutter inside the already available contact. Without that addition a constant scale and uniform spin make the duration independent of memory.

[Channel tests](bench.json) · [Spin reference](orientation.json) · [Return tests](return.json)

## Geometry

Choose the fixed inner scale $s_*=(1+\sqrt3)/3\approx0.9106836$. The [existing support equations](../../../notebook/TriOcta_Lab/web/inner-gate.js) use $t=(1-\sqrt3\tan\theta)/2$ on the first 30°. At 15°, $t=2-\sqrt3$ and the leading support factor is $1-t+\sqrt{2(1+t^2)}=3(\sqrt3-1)$. Its product with $s_*$ equals 2, the contact threshold. That factor increases toward 30°. The other increasing support is still below threshold at 15° and the decreasing support never reaches it. Reflection gives an open interval of 15° to 45° in each 60° sweep. The ordinary contact lasted exactly 75 of 150 ticks and 255 of 510 ticks, independently of the lesson. The finite octagons agreed with the support test in 18,192 comparisons across three panels. The smallest observed cut margin was 0.35741.

Let $q=6\theta$ in consistent angular units and let $w\in[-\pi,\pi]$ be the signed inner opening. Contact means $\cos q<0$. The [local sender](local.mjs) reads three current powers on its own two faces. Write $R=P_0-(P_1+P_2)/2$, $I=\sqrt3(P_1-P_2)/2$. During contact let the spring conduct only when

$$
R\cos q-I\sin q>0.
$$

This is the sign of $\cos(q+w)$ when the carrier is resolved. Of two semicircles displaced by $w$, one extends beyond the other by exactly $|w|$. The duration fraction is $|w|/(2\pi)$. For positive spin, positive $w$ touches the trailing edge of contact and negative $w$ the leading edge. A common turn of the two inner faces cancels. The existing contact sizing law within a spin is unchanged. The sixfold rotating projection, the choice to qualify the spring, and the local velocity detector are experimental additions.

### One spring with a known start

The receiver counts its own spring residuals using the NGI 07 local detector. In a sweep of $2L$ ticks the contact contains $L$ midpoint samples. A count $C$ gives half-width $k=\pi C/(2L)$ with ideal rounding error at most $\pi/(4L)$. The face difference must stay effectively constant over the measurement. No pulse could mean zero, a tiny opening or a broken link, so the decoder refuses it. A fully occupied contact has no usable sense.

The 510-tick aligned sweep delivered every one of 508 signed interior grid messages exactly. All 508 blocked cases were unreadable. For 512 test preparations including endpoints, the target face matched the original 042 write routine and all receiving oscillator coordinates matched equal-time free evolution exactly. This comparison uses copies only in the external test. Position and velocity do respond to the spring. The detector reads those fields. Accumulators remain clamped.

## Removing the shared start

The [two-route variant](duplex.mjs) connects the two available inner faces to the two outer faces simultaneously. One spring reports the ordinary contact and the other reports the qualified pulse. Let $M$ and $C$ be their local event counts on one complete contact. Start listening at an unknown angle. At constant speed the receiver obtains

$$
\hat k=\frac{\pi C}{2M},\qquad |\hat k-k|\le\frac{\pi}{2M}.
$$

For example place the first sampled open tick at time zero, the start at $-a$ and the end at $M-1+b$, with $a,b\in[0,1]$. A pulse covering the last $C$ samples starts between $M-C-1$ and $M-C$. Its fraction lies between $(C-1+b)/(M-1+a+b)$ and $(C+b)/(M-1+a+b)$. Extremizing over $a,b$ gives $(C\pm1)/M$. The leading case follows by reflection. This argument assumes one unbroken pulse touching exactly one edge and error-free event decisions. The code declines unresolved and incomplete pulses.

At 150 ticks, with 92 nominal ticks per 60° and a random starting angle, all 508 random signed openings with magnitudes 15°–165° were received within the bound for each tested period setting of −5%, nominal, +5% and a uniform draw within ±5%. The maximum error in the random-period run was 1.915°. Six of 508 interior grid cases near the endpoints were refused. **Reversing spin without warning reversed every decoded sense**, although the magnitude stayed within bounds.

### Read the change of dominant arc

The [marked reference](marked.mjs) uses two further existing events. A second arc crosses at 20.75357° and both support peaks agree at 30°. Suppressing only the reference spring between these events leaves one short pulse and one long one. Their order reveals direction. The width route is unchanged. The reference mask matched the labelled finite arcs at 36,000 angles. This asymmetric qualification is a new routing choice.

| 150-tick test on the same 512 openings | Inside reported bound with correct sense | Refused | Wrong |
|---|---:|---:|---:|
| Unknown start, random spin sense, constant period within ±5% | 512 | 0 | 0 |
| Same with uniform residual noise ±0.0001 and threshold 0.0002 | 512 | 0 | 0 |
| Same with noise ±0.0005 and threshold 0.001 | 0 | 512 | 0 |
| Additional sinusoidal speed variation ±5%, ignored | 476 | 2 | 34 |
| Same with speed allowance | 510 | 2 | 0 |
| Additional speed variation ±15%, ignored | 174 | 258 | 80 |
| Same with speed allowance | 254 | 258 | 0 |

For known maximum/minimum speed ratio $r$ and time fraction $d$, the angular fraction is bounded by $d/(d+(1-d)r)$ and $dr/(dr+1-d)$. We use the lower and upper sampling bounds in those expressions. A wider interval can require more edit refusals. The 6,480 additional static direction and start probes all passed. A constant period mismatch and changes of speed within one contact are different tests.

## Use the next opening to echo the decision

The [return path](echo.mjs) uses three consecutive 60° sweeps with an aligned start and sense. The first sends the qualified pulse. The second returns its measured signed count through the reversed spring, using a temporary rotating projection of that count. The inner clock reads its own current powers again and compares projected pulse length and edge. The third sends an entire ordinary contact as permission only for a match. A silent acknowledgement gives no permission. The receiver changes no oscillator bearing to remember the echo. It keeps transient counts and edge flags. No original lesson is queried.

Three sweeps at 50 ticks each use 150 updates at 1.2° per tick, 25 contact samples per sweep and a 1.8° half-width allowance. The fine version uses 1,530 updates and a 0.1765° allowance. The aligned tests are separate from the marked reference above.

- All 512 random signed openings in 15°–165° passed at both precisions.
- Blocking any one leg, adding one count forward, subtracting one on return or reversing only the forward spin refused all 512 in each condition.
- Adding one count forward **and** subtracting one on return confirmed 512 wrong widths. Reversing both spin senses confirmed 512 wrong signs. A round trip can agree even when the two errors cancel. These are message failures measured before any edit. They are not 512 claims of corrupted learning.

## Reproduction

Use Node 24.24.0 in Command Prompt in this directory with the sibling folders in place.

```cmd
conda activate torment
node bench.mjs
node orientation.mjs
node return-test.mjs
```

The tests use prepared, settled 042 faces and an external grader. They exercise the channel on a grid and continuous openings. The parent study separately evaluates learned decisions. Variable-speed, timing-error and noise cases are deliberate perturbations of the numerical model. No mechanical slew, energy or hardware behavior has been established.
