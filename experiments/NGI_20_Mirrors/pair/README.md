# NGI 20 · Two mirrored triads as a phase reference

**A common quarter-turn preserved 512 of 512 signed returns. Another clock carrying the same sign passed 412 of 512 comparisons.** Matching its three counter residues increased that to 512. The retained angle identifies a lesson under the tested preparation. Its value alone cannot establish who sent it.

## A causal paired comparison

This control uses the existing Research 042 receiver pair on the two opposing 043 tetrahedral faces (6,5,3 and 1,2,4). It is separate from the 047 single-triad replay. We import the [mirror experiment](../../../notebook/TriOcta_Lab/web/portal-mirror.js), [gate](../../../notebook/TriOcta_Lab/web/portal-gate-math.js) and [three-panel readout](../../../notebook/TriOcta_Lab/web/portal-panel.js). The initial geometry assigns opposite tilts of 0.30 rad and one uniformly random bearing. No mirroring constraint acts afterward. All three counters are drawn independently from the four drive residues. Sender and both receiver accumulators stay clamped to zero.

1. Broadcast a signed ±1% donor norm change via the existing gain and spring over seven gate samples at scale 0.84 (28.5° to 31.5°). Remove the sender, then evolve both receiving triads independently for 4,096 updates.
2. Launch an experimental paired observation carrying the two balanced sums. Allow an unknown rotation of the travelling pair. The local triads continue for 15 free updates. We assume intact simultaneous delivery to a common reader. No write-back, second signal through a spring, extra clock, gap-selection claim or saved unturned reference is involved.
3. Compare only the phase difference from the incoming pair against that from the currently evolving local pair. Neither original bearing, donor, sign nor counter enters this comparison. A separate sign decoder uses the original interval rule fitted on 256 other starts with both signs. Test on 256 new starts with both signs. Counts share starts across signs and interventions.

Let A and B be the nonzero collective sums divided by √3. The existing panel rule with weights w cycling over three cube roots of unity gives power |A+wB|²/3. The weighted sum of the three powers recovers A times the complex conjugate of B, since the first and second harmonics sum to zero. We read D as the argument of this recovered product with fixed panel labels at 30°. The largest angular discrepancy from directly taking the product was 1.34 × 10⁻¹⁵ rad or less.

Under phase errors a and b the new D equals D + a − b modulo 2π. An unknown common rotation cancels exactly. This identity holds for any two nonzero sums. The mirrored preparation carries the earlier sign in D. A physical turn interpreted with opposite handedness in each local frame would instead shift D by twice the turn. Shared channel registration matters.

## What survived

A return passes when the absolute wrapped difference between the incoming and current angles is at most 10⁻⁹ rad. This is an illustrative precision choice. Sign decoding uses only the incoming angle. The absolute control tests a single first-face angle at the same tolerance. A wrong-lesson control sends the opposite sign from an otherwise identical preparation.

| Incoming pair | Sign decoded correctly | D match | D match at 10⁻⁷ rad |
|---|---:|---:|---:|
| Own, unturned | 512 | 512 | 512 |
| Own, both +90° | 512 | 512 | 512 |
| Own, same random rotation | 512 | 512 | 512 |
| Own, first +90° only | 256 | 0 | 0 |
| Own, +90° and −90° | 0 | 0 | 0 |
| Own, common +90° with independent 10⁻⁹ rad errors | 512 | 268 | 512 |
| Own, common +90° with independent 10⁻⁷ rad errors | 492 | 4 | 268 |
| Another clock, same sign | 512 | 412 | 512 |
| Another clock, same sign and matched counters | 512 | 512 | 512 |
| Another clock, opposite sign | 512 | 0 | 0 |
| Own, opposite sign | 512 | 0 | 0 |

At +90° the absolute control lost all 512 matches. All foreign tests applied the same +90° to both arriving faces. Another clock means the next preparation cyclically. The matched test substitutes the local donor and receiver counter residues into that different start and reruns the entire experiment. The donor offset and receiver bearing remain those of the other preparation. Independent Gaussian errors are per face during transmission. No learning adapts to noise. The sign decoder extrapolates beyond its calibration interval for large differential errors. Treat out-of-range classifications cautiously.

## Why counter matching matters

In the nonzero clamped 042 dynamics, a rigid common phase shift rotates every complex update by the same amount. Norm, proximity, Z-mode shell drive and both applied couplings are unchanged. With the same donor sign and counters, the remaining random changes of donor offset and common receiver bearing can therefore disappear entirely from D. Those matched alternative senders differ from the local packet by at most 6.76 × 10⁻¹⁵ rad here. No angle-only rule can reliably separate physically identical observations. Exact turn cancellation requires simultaneous access to both faces. Applying the same method to a lone 047 packet would require an additional reference or encoding rule.

[Scores](scores.csv) · [Paired event ledger](trials.csv) · [Code](pair.mjs)

Run in a Conda-enabled Command Prompt here.

~~~cmd
conda activate torment
node pair.mjs
~~~

The command checks both tables byte for byte with the local runtime. Append --write to regenerate. Seed 2081701 sets calibration, 2081702 sets test preparations, and 2081703 supplies the rotations and per-face errors. In the ledger, label is the arriving sign and sign is the local one. The axes and D errors are absolute wrapped radians. No native state or Lab code is changed.
