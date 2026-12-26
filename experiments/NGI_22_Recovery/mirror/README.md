# NGI 22 · Recover the upper launch from a lower-side triad

**A return can reveal its departure gap if the lower reader can inspect the triad before discarding it.** In 256 Exchange runs with all upper observations hidden, the lower reader inferred 73,835 of 128,069 upper exits. The consecutive signs it recovered also identified 14,515 of 81,897 upper flips and 14,712 holds. Every answer agreed with the grader. This is an added observer. Its answer depends strongly on what survives rejection.

## What is actually available

The ordinary 047 packet carries a labelled normalized complex triad. The Lab uses it in the local comparison even on a return it rejects. Here a lower contact supplies that packet, the current local normalized triad, its Z bearing, a local pole-change reading and a tick. No upper contact, sign, launch record, flight ID, seed, magnitude or verdict goes to the main decoder. The comparator may see a **rejected** packet before discard. Hiding those packets leaves only 4,563 recovered exits and 463 detected reversals. This goes beyond the timing-only NGI 22 pilot.

The [NGI 20 companion](../../NGI_20_Mirrors/README.md) conjugates the complex triad. Its three signed channel areas reverse. Undoing that known sign gives exactly the same information as using the original packet. A common complex phase turn leaves the three areas unchanged. This calculation uses the labelled channels, which contain more than the single collective phase difference. It needs no second independent oscillator, reflected transmission or assumption that the upper and lower histories are identical.

## How to bound the bearing without knowing the launch magnitude

Use the native update_z readout with the recorded coefficients. For nonzero Ω, write κ = ‖Ω‖ and w = Ω/κ. Form the signed areas

    C = 0.5 (Im(conj(w₂) w₃), Im(conj(w₃) w₁), Im(conj(w₁) w₂)).
    θ = (t + offset) π/6
    M = sign(cos(3(θ − 0.244))) (cos θ, sin θ, 1)
    Z / κ² = C + r M
    r = 0.618 |cos(3(θ − 0.244))| exp(−0.577 τ) / (κ (1 + κ)).

Here t is a sample index and τ is elapsed model time. Only the sign of the macro term matters. The reader allows every positive r. Since only the direction is needed, it tests the line segment (1−u)C + uM with 0 ≤ u ≤ 1. The change of variable is u = r/(1+r). Endpoints, ties and zero are retained conservatively. Contact itself requires valid nonzero Z. Every tested half-space becomes an interval for u. The implementation relaxes the scalar inequalities by 10⁻¹² and interval comparison by 10⁻¹⁴. This is a floating-point replay with explicit tolerances.

1. Begin with all twelve possible offsets. On each lower contact, keep the offsets whose current local segment can point along the measured horizontal bearing with nonpositive height. The coarse control uses just the nearest pin's 120° sector for this calibration.
2. Decode arrival d from the lower bearing and local reversal as in NGI 21. For every remaining offset at tick t−15, keep those launch pins j for which the **packet** segment can have nonnegative height and point into j's nearest-pin sector. Sector j requires its horizontal dot product with the j axis to meet or exceed both others. Exclude j = d because the route turns ±120°.
3. Answer on one surviving j. Decode the upper post-launch sign as j−d modulo three represented by ±1. If the previous lower arrival was exactly two ticks ago and both signs are known, their inequality identifies a reversal at t−15. The upper end has no opportunity to change in between under this registration. No earlier unresolved answers are retrospectively changed here.

## What the controls say

The 30° start, 15-tick flight, 82° reach, standard local reversals and zero-kick replay match NGI 21. Counts combine seeds 15100–15227 and 25100–25227 with 5,000 ticks each. Grading includes all upper flips, even those with no surviving lower delivery. Events in the same preparation are correlated.

| Local rule | Correct exits | Wrong exits | Declined exits | Correct upper flips | Wrong flip or hold calls |
|---|---:|---:|---:|---:|---:|
| Arrival pin alone, direct two-choice inverse | 0 | 0 | 128,069 | 0 | 0 |
| Packet with each clock offset independently allowed on every reading | 0 | 0 | 128,069 | 0 | 0 |
| Packet narrows one persistent offset, no current triad | 98 | 0 | 127,971 | 0 | 0 |
| Calibrate using nearest lower sector and current triad | 46,645 | 0 | 81,424 | 10,940 | 0 |
| Calibrate using lower bearing and current triad | 73,835 | 0 | 54,234 | 14,515 | 0 |
| Same calibration, withhold rejected packets | 4,563 | 0 | 123,506 | 463 | 0 |
| Correct registration supplied | 74,763 | 0 | 53,306 | 14,640 | 0 |
| Deliberately misregister by one tick | 94,378 | 1,313 | 32,378 | 35,214 | 1,619 |

The wrongly registered control produced one empty set and frequently claimed certainty despite using the wrong clock. It is unsafe. With the correct registration, reading the packet directly, reading its conjugate, and reading a differently rotated conjugate on every return gave identical decisions. Shifting the reader’s local tick origin by the seed modulo twelve also preserved every calibrated decision. The sign and channel conventions matter. Arbitrary channel swaps, jitter and incoming noise are outside this result.

The [first twelve witnesses](witness.csv) include seed 15100. At lower tick 1,004, A receives a packet inferred to have left upper B at tick 989 with a positive launch sign. The preceding sign was negative. The upper observer’s withheld record confirms a reversal on a rejected contact.

## Why some uncertainty is unavoidable under these assumptions

The code constructs two geometry histories with identical lower observations. Lower B launches at 12. At 27 both upper states use the same normalized triad proportional to (1, 2i, −0.5−i). The upper Z formula above with κ = 2 gives a bearing of 20.297° and selects C with no reversal. With κ = 4 the bearing becomes 39.041° and A reverses. Both send exactly the same normalized packet to lower B at 42. Even the registered reader leaves the upper letter open. This is a scripted test of the instantaneous readout and Exchange law. It does not establish that two full native trajectories reproduce these scripted histories.

## Reproduction

With Node 24.2 or newer and the NGI 21 recordings, use a Conda-enabled Command Prompt in this folder.

~~~cmd
conda activate torment
node mirror.mjs "%SAMPLES%"
~~~

Add --write to regenerate [per-seed results](mirror.csv), [combined counts](summary.csv) and [witnesses](witness.csv). In the output, unique counts measurements with one surviving offset, including controls with a supplied offset. A conflict is an empty launch set and contributes to declines. The stale arm keeps scoring subsequent cases separately to expose incorrect singletons.
