# NGI 08 · Which repairs can the stored map justify?

**With an intact first-write map, a known writer, an interior width and a bounded slip, the outer clock sometimes has enough information to recover without asking the inner clock again.** On these layouts a modified normal selection made that possible in every eligible case. A damaged map can still suggest an incorrect repair with complete confidence.

## Start with the negative result

Two lawful histories gave the same measured sign and width and agreed within $4.89\times10^{-15}$ over all 48 numerical fields after the final 4,096-update hold. They required different corrections.

- A's bearing was accurate. Its map rotated by +4.20576°.
- B's map was accurate. Its bearing slipped by −2.10288°.

Both led to the same −2.10288° estimate. Acting on it repaired B and harmed A. The [collision experiment](collide.mjs) constructed both histories using four lessons, a guarded first X change and free holds. [Recorded inputs, maps and final states](collide.json) include two further collisions involving a flipped sign with the old writer and the 180° alias.

A return message agreeing with a receiver's reading cannot detect the first collision. Both inner memories would confirm the same message. An independent observation of the map or a separate trustworthy fault bound is necessary for a general safety claim.

## Reproduction and controls

The [reviewed reference](pilot.mjs) reproduced [the supplied results](replay.txt). It gave 438 and 416 successful guarded writes on the original and GPT pilot banks, 854 successful large-slip repairs and undos, 854 faulty estimates under a flipped check sign and 854 undetected 180° slips. The signed opening alone did not prevent a wrong move. The six-window count checks reproduced the 0 → 381 substitution, all 97,500 single-window tests and 584 / 390 wrong words at −5% / +5% period mismatch.

The experiments below use the original and **NGI 06 fresh** banks, with 438 and 414 eligible first writes. These are 852 requests over repeated layouts. All assume the first writer used half-blend placement, cap 9, the conservative lower edge of the 8-bit width interval, the standard angle branch and 5° sign margins. The integer selector and old cue labels stay outside the repair test.

| First-writer rule | Correct unique repairs at 50°–79° | Ambiguous | Incorrect repair with inverted sign | False movement on +1° map rotation alone |
|---|---:|---:|---:|---:|
| Pilot ratio with reconstructed map check | 534 | 318 | 0 | 500 |
| Center of admissible angular normals | 852 | 0 | 0 | 0 |
| Geometric mean of bounded ratio endpoints | 852 | 0 | 0 | 4 |

Here the audit tries all candidate bearings first. It requires a unique compatible root before it tests the transmitted sign. Every reversed sign produced a refusal. All 318 ambiguities in the first row used the pilot's choice of $r=1$. The center rule was developed after inspecting those cases. These results motivate a prospective trial on new layouts.

## Centering the admissible normal

Let $p=\arg(TX)$, $m$ be the original bearing and $d$ the cosine between the normalized images of X and Y. The standard odd map has $d=1/2$. At the first reversal $p$ is $2m$ or $2m+\pi$ modulo $2\pi$. Thus there are four candidate bearings $m_\ell=p/2+\ell\pi/2$. Keep those within 80° of the current measured angle. Check that the map preserves the calibrated determinant and image cosine.

For each candidate reconstruct its protected arc with the known width bin. Let $a=\cos(m_\ell-p)$ and $b=\cos(m_\ell-p+\pi/3)$. The input normal is proportional to

$$
n(r)=\left(ar,\frac{-ar/2-b}{\sqrt{3}/2}\right),\qquad r=\|TX\|/\|TY\|.
$$

Intersect the signs, guard and aspect constraints as usual to get ratio bounds $L,H$. Choose the angular midpoint between $n(L)$ and $n(H)$ by adding their unit directions. Since the normal is affine in the ratio, this gives

$$
r_*=\frac{L\|n(H)\|+H\|n(L)\|}{\|n(H)\|+\|n(L)\|}.
$$

The candidate passes the ratio check if $|\log(r_*/r)|<10^{-7}$. This is a numerical audit threshold. The new writer spends the available length ratio on centering the allowed normal, which can increase distortion. It has no extra marker bit or stored initial angle. The observed maximum aspect was below 9.

[Audit and candidate writer](guard.mjs) · [Per-request results](grid.csv) · [Fault checks](grid.json) · [First failures](first.json)

## A conservative fallback without a second message

The [envelope](envelope.mjs) tests all 254 interior width bins at the compatible angle roots. It charges 254 software hypotheses and retains the present map and bearing. This requires a reliable first write, a known policy and the explicit prior that endpoint bins are excluded. Refuse when multiple angle roots survive. If one root survives, the smallest compatible bin gives the narrowest protected arc because the lower bound on half-width increases monotonically within a sector. This is the [nested-arc property](../../NGI_07_20261225/blend/README.md).

| Experiment | Original | NGI 06 fresh |
|---|---:|---:|
| Eligible first writes | 438 | 414 |
| Unique bearing using outer map alone | 438 | 414 |
| Also unique width | 254 | 226 |
| Correct requested undo with conservative lower bin | 438 | 414 |
| Guarded other-primary changes allowed conservatively | 0 | 0 |
| Guarded other-primary changes with correct bin | 0 | 40 |

[Live regression](live.json) uses actual 042 updates. A correct first width and initial supervision are still required. After the slip only the current local reading and map enter recovery. The requested undo selector is supplied separately. Every undo restored the primary gains and all signs after 4,096 free ticks. The other-primary comparison is an [immediate readout check](safe.json). This conservative fallback can discard useful opportunities.

## Limits and sensitivity

- A 180° slip produced a clean reading. At 120° and 150° all 852 histories received incorrect movements. At 90° all declined. The bound on actual disturbance is an assumption. An observed small residual cannot certify it.
- [Width substitutions](width.json) tested all 215,556 other interior width bins. Of these, 57,254 passed the center check and identified the correct angle. All corresponding nominal undos preserved the signs. However 12,498 of 14,770 admitted guarded changes of the other primary lost a sign. A further 354 lost a margin. At an adjacent bin, no nominal sign changed wrongly but two margins failed. These are immediate map predictions. No independent hold is claimed for this sweep.
- [Calibration sweep](sensitivity.json) rejected both senses of the tested fixed rotations from 0.0001° through 180° for the center policy. A targeted search instead solved the deterministic ratio equality and found a false repair for some map rotation on 504 of 852 histories. The smallest found was the 4.20576° example above. This is a finite search, no universal lower bound.
- Before the first write and after undo, the map does not furnish the same angle redundancy. The detector refuses automatic movement there. An inconsistent tag can still be flagged without indicating which datum was wrong.

## Reproduce

From Command Prompt in this directory, with Node 24.24.0 and the sibling checkouts present, run

```cmd
conda activate torment
node reproduce.mjs
node grid.mjs
node sensitivity.mjs
node collide.mjs
node width.mjs
node safe.mjs
node live.mjs
node check.mjs
```

The driver checks the supplied pilot digest and normalized prior dependencies. It runs the pilot with read access only. Its generated [API excerpt](api.mjs) supplies enrollment and the original writer for comparisons. [Grid](grid.mjs) and [sensitivity](sensitivity.mjs) use fast algebraic trials, with the live checks in [live.mjs](live.mjs) and [collide.mjs](collide.mjs). The final command regenerates and compares eleven files. This is standalone local numerical work.
