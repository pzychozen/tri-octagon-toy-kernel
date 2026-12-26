# NGI 06 · What the two inner edges remember

**An inner pair alone reveals the opening. Reading its position in the outer frame needs one shared phase reference.** The opening can replace a separate half-width register. The reference is an additional measurement capability. This result applies to the ordered endpoint encoding tested here.

## A pair of histories that forces different decisions

Use the 05 outer reader with X at 0° and Y at −120°. Teach both positive, then teach the rotated pair X′ positive and Y′ negative. Request a reversal of Y while keeping X's gain and both later signs. The old interval (−90°, −30°) lies strictly inside each later interval. The combined midpoint stays −60° and the half-width stays 30°.

| Rotation | Later interval | Inner opening | Is an edit possible at aspect ≤9? | Gains on X′, Y′ after the same forced edit |
|---|---|---|---|---|
| −115° | (−145°, −25°) | 120° | No | −0.36423, −0.21294 |
| −65° | (−95°, 25°) | 120° | Yes | +0.16384, −0.46440 |

The local inner and outer power triplets agreed across histories within 1.78 × 10⁻¹⁵ before editing. Both runs used four 0.5-magnitude lessons, one correctness bit per lesson, one update per lesson and a 4,096-update hold after each pair. The protected interval used the last two lessons only, with a supplied block boundary. For diagnosis the evaluator then forced the same candidate in each run, even the unsafe one. With q = 3, r = 2 and the new outer bearing 30°, the map has diagonal entries √(3/2), off-diagonal entries −1/√2 and aspect 2 + √3. Its normal points at 0°. After another 4,096 updates the X, Y gains were +0.5, −0.5 in both runs to within 10⁻¹⁵.

**Why the first must fail under the cap.** For any invertible linear map T, write n = TᵀC for the effective normal with C a unit readout direction. Its angle θ must lie in (−30°, 90°) for the requested primary signs and in (−145°, −25°) for the first history's later signs. On their intersection,

\[
\frac{\|TX\|}{\|TY\|}
=\frac{n\cdot X}{-n\cdot Y}\frac{-g_Y}{g_X}
=\frac{2}{1+\sqrt 3\tan\theta}\frac{-g_Y}{g_X}
>10.3987
\]

even allowing 10⁻⁹ error per requested gain. This ratio cannot exceed the singular-value ratio. The obstruction is the distortion budget. Thus the combined interval and the two local power triplets cannot in general determine even whether a safe bounded edit exists.

## What a coherent comparison adds

Write A, B for the balanced inner sums and O for the continuously evolving second outer sum. Each phase difference uses only the three registered powers through atan2(√3(P₁−P₂), 2P₀−P₁−P₂), with a nonzero cross signal. Set

\[
L=\arg(A\overline O),\quad H=\arg(B\overline O),\quad
d=(H-L)\bmod 2\pi,\quad c=L+d/2,\quad w=d/2.
\]

Keep the lower-to-upper ordering fixed. At the first protected lesson d = π. Taking the principal signed difference instead reversed 6 of 16 clean semicircles through rounding in this run. The ordered reader reversed none. A zero opening is ambiguous without a protocol for initialization or invalidity.

One can measure d directly from B against A. Then only L needs a cross-shell power triplet. Across all tested perturbations this six-power route and the two cross-shell triplets agreed within 2 × 10⁻¹⁴ radians. O is a convenient reference. Another registered sum and a known conversion to O would work too. A common rotation of both inner sums preserves **all** inner-local powers for every probe and shifts both endpoints in the outer frame. In a separate half-turn control both local pairs had exactly equal recorded powers after 4,096 ticks, yet opposite membership at 0°.

**Cost.** Two inner endpoint phases store two continuous quantities. The encoding uses independent turns of both inner faces and coherent cross-shell observation. No persistent numeric width or stored reference sample is needed for the protected set. A supplied first-lesson signal identifies initialization. The example retains the 05 combined half-width separately. These operations are proposed software access to the 042 faces. The free equations and the portal coupling are unchanged.

## Drift and errors

The [audit](audit.mjs) uses independent mirrored 042 preparations, random relative bearings, separate counters and four zero-clamped accumulators. In the storage tests it writes requested endpoints directly to isolate representation from learning. Sixty-four matched cases have random centers and half-widths 30°, 60°, 90° or uniform between 6° and 89°. Each margin probes both sides of each original endpoint, 256 decisions per column. No guard or repair was applied. If perturbations lengthen the oriented arc beyond π, this diagnostic reads it as written and counts those cases separately in [audit.json](audit.json).

| Perturbation | Wrong at 0.25° | Wrong at 5° |
|---|---:|---:|
| Clean, all four turned together, or inner turn before measured write | 0 each | 0 each |
| Uniform random common inner turn after write | 128 | 127 |
| Independent uniform ±1° face turns after write | 93 | 0 |
| Both edges 1° outward | 128 | 0 |
| Common inner slip 0.0001° per tick | 128 | 0 |

With small phase errors a, b, o on A, B, O, the center moves by (a+b)/2 − o and the half-width by (b−a)/2, provided the ordered edges do not cross. Thus the last test shifted the center by 0.4096° without changing width beyond roundoff. Under ±1° per face each endpoint can shift by up to 2°. The 5° column measures **angular clearance of the probe**, distinct from a gain requirement under a distorted input map.

After 128 settling ticks and 4,096 free ticks the worst clean endpoint error was 4.45 × 10⁻¹⁵ radians or less. In a 16-case subset a 65,536-tick hold stayed within 1.78 × 10⁻¹⁵. Omitting the 128 post-tilt settling ticks let the lower edge drift 0.003439 radians while the upper edge stayed within 2.45 × 10⁻¹⁵. The two equally tilted faces in the upper reading share their transient. The lower reading compares opposite tilts. These finite trials do not establish indefinitely stable storage.

Run `node audit.mjs` from this folder with Node 24.24.0. The optional first argument selects the toy checkout used by the sibling NGI 05 continuous code. Standard output contains the full JSON record, including the first wrong probe per condition. All test code runs locally.
