# 031 · What neutral polarity can hide

[Notebook](../START_HERE.md) · [Figure](neutral_triads.png) · [Derivations and controls](checks.md) · [Replay totals](water_seed24.csv) · [All neutral observations](neutral_seed24.csv)

**The white pixels in the water plots deserve their own readout.** A domain can lose its net direction while its three phases make an almost perfect triangle. With the threshold in the three supplied scripts, every neutral sample must have third-harmonic coherence above 0.901. The lab's two optical faces can distinguish the two orders of those phases.

![Two channel orders at SRG transfers four and five, and coherence versus the magnitude of the phase sum for all 9,087 neutral water samples](neutral_triads.png)

## Start with the opening

[Emergent Z, pp. 4–6](Emergent_Z.pdf#page=4) describes the single axial opening from the November 20 construction. Two sets of three triangular faces meet at the seam. The vertices in Eqs. 6–12 recover the [45° drawing](../TriOcta_Lab/Triangles.png) with side 2, circumradius 2/√3, face altitude √3 and opposite vertical shifts of √(3/2). The paper permits general tilt. The axial view shows one triangle because reflection through the base plane preserves the projected coordinates.

The paper then adds a phase for a possible 60° change of orientation. The two projected triangles of the [regular inverted tetrahedral pair](../029_Dual_Tetra_Color/README.md) come from a different operation. The November 21 paper documents the geometric motivation for alternation. It leaves the coordinate map from the six faces to the eight vertices open.

## A connection to the lab you can already see

In **SRG replay**, choose **Balanced**, positive helicity and turn **Helicity flip** off. At the 550 nm marker, compare [transfers 3–6](srg_comparison.csv). We used the phase of each occupied corridor in the positive row, with unit weight per channel for the water readout.

| Transfer | Length of phase sum | Water polarity | Triad coherence | Bright detector |
| --- | ---: | ---: | ---: | --- |
| 3 | 3 | −1 | 1 | Center |
| 4 | 0 | 0 | 1 | B |
| 5 | 0 | 0 | 1 | A |
| 6 | 3 | −1 | 1 | Center |

The 120° spacing makes the ordinary arrows cancel. Tripling their angles makes all three point together. Exchanging the last two channels reverses the order around the circle. Neither polarity nor coherence magnitude records that order. The optical difference does.

This gives a way to distinguish two possible meanings of a “flip.” Turning all phases by 60° reverses the signed height of the November sheet at a fixed probe while leaving the optical powers unchanged. Swapping channels 2 and 3 exchanges A and B at this marker while leaving the mean sheet unchanged. Both operations can be tried independently of helicity. These are distinct tests of the author's original question about the opening.

## Replaying the water figures

The [water paper, pp. 76–79](recursive_water.pdf#page=76) shows three polarity maps. I ran the supplied scripts unchanged with a fresh NumPy seed of 24 before each. These are new realizations. The original figures have no supplied random seed. Each row below counts domain updates, including initial transients.

| Script | Updates × domains | Neutral | Smallest neutral coherence | A leads | B leads |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Biased](polarity_over_time.py) | 1,000 × 100 | 24 | 0.902792 | 17 | 7 |
| [High noise](variant_1.py) | 1,500 × 200 | 3,811 | 0.901842 | 1,811 | 2,000 |
| [Low noise](variant_2.py) | 2,000 × 200 | 5,252 | 0.901436 | 2,619 | 2,633 |

Across 800,000 samples there were 9,087 neutral observations. Of these, 8,511 were also in the middle regime by the deviation tests. The middle regime describes how the directions sit against two fixed grids. Triad coherence describes their relative spacing. The two can coexist.

The biased run was entirely negative for 951 of its 1,000 time slices. In the low-noise run, 6,037 of 6,594 observed reversals went directly from one sign to the other at the saved cadence. Only 557 had an intervening neutral sample. Counting neutral pixels as all flips would miss most reversals. This comparison is descriptive. Both coupling and noise change between variants.

The lab's [equal-amplitude optical comparison](../TriOcta_Lab/OBSERVATIONS.md) put at least 97.77% of the normalized three-mode power on one face in every neutral sample at x = 1, y = 0 and 550 nm. The broadband luminance favored the same face in every case here. The analytic power bound applies only to the monochromatic comparison with unit phasors. This is a calculation on simulated angles. [Appendix H](recursive_water.pdf#page=87) describes the limits of the water interpretation.

## What I would take into TriOcta Lab

1. **Add a shared observation first.** Put the ordinary phase sum, third-harmonic coherence and signed A−B contrast at one cursor. Offer unit phase weights and the saved channel amplitudes as clearly distinguished inputs. Keep phase-only readouts undefined when a required channel vanishes. A saved baseline check found no neutral rows in the existing seed 24 TORMENT run. The balanced replay gives an immediate positive control.
2. **Show the signed sheet and its square together.** [Emergent Z, Eqs. 18–22](Emergent_Z.pdf#page=8) and [the water cosine measure, p. 55](recursive_water.pdf#page=55) give an exact threefold-to-sixfold projection with a common angular reference. The [derivation](checks.md) also shows what eight and six equally spaced samples can each recover.
3. **Keep the historical water ring as a separate optional replay.** Preserve all three presets. Show update regime and polarity separately. The sign in the printed and executable sixfold update pushes away from its stated targets. A restoring-sign control would answer a useful question alongside the original.
4. **Use [Recursive Cycle, pp. 1–7](Recursive_Cycle.pdf#page=1) to organize comparisons.** The circle, vesica, partition, eightfold order, intermediate region, sixfold projection and coarse circle describe a proposed sequence. The scripts only classify three local regimes. They impose no seven-stage itinerary. A resolution control can test which distinctions disappear under angular averaging.

This review changes no lab, kernel, accepted reference or original source. All six inputs match the local [17666655 archive](../../../trioctagon-physics/research_files/sources/Zenodo_research/17666655/) byte for byte. The comparisons and algebra here are later observations. They do not recover the historical derivation of the native equations.
