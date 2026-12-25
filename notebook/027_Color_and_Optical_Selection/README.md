# 027 · Color and optical selection

24 December 2026 · Discussion after the base walkthrough · [Notebook](../START_HERE.md)

**Question for TriOcta Lab.** If two states look identical to a particular diagnostic, can an optical transformation distinguish them? If it can, which differences survive color integration? The author introduced the acousto-optic work here as a theoretical example of selection in a dynamic medium. No device work or change to the kernel follows from this entry.

## What the plots show

Read the three [orientation](annot_orient_967ebd6f.png), [coherence](annot_coherence_967ebd6f.png) and [ring-sector](annot_sectors_967ebd6f.png) plots against the same horizontal coordinate. Values below are visual estimates.

- Near s ≈ 1.43, horizontal and vertical sector fractions are each about 46%. The dominant orientation switches from vertical to horizontal.
- Coherence dips near 1.40, recovers to roughly 0.62, and falls almost to zero near 1.57. The orientation is already horizontal at the second dip.
- The diagonal fraction keeps growing, reaching about 32% near s ≈ 2.2. The horizontal label alone hides this redistribution.

**Open definitions.** What is s? How were the sector boundaries, orientation and coherence calculated? The files give no documented identification of s with normalized separation d/(2R), time or inner shell scale. The monograph limits d/(2R) to [0,1], while the plot extends to 3.5.

## A proposed test using one state

The [phase triad](../TriOcta_Lab/v40/phase_triad_sync.py) measures C₃ = |Σ exp(3iφⱼ)|/3. The [triadic glyphs](rainbow.pdf#page=44) suggest asking how a 120° configuration appears to a different observer.

As a toy choice, let three equal, coherent contributions arrive at a common point with equal path lengths. Give them the three recorded phases. Normalize the intensity there by the fully aligned intensity, I = |Σ exp(iφⱼ)|²/9.

| Input phases | C₃ | I |
| --- | ---: | ---: |
| 0°, 0°, 0° | 1 | 1 |
| 0°, 120°, 240° | 1 | 0 |

The second sum vanishes because the three unit phasors close a triangle. Tripling those angles aligns all three. This is a check on the information retained by two observations. It assumes equal weights and says nothing yet about perceived hue, the author's plotted coherence, or a physical light source. No second state is needed.

## What would make the color experiment informative?

1. **Separate the pupils.** [Pages 2–6](rainbow.pdf#page=2) define the vesica intersection, whose mask is D₊D₋. The cosine carrier on page 6 follows from adding two shifted fields D₊ + D₋. Compare both against a single disk with matched incident power. As d approaches 2R the intersection closes while the two disks still transmit. Record total flux separately from normalized sector shares.
2. **Keep the phase in the right plane.** A spatial phase mask inside the page 4 integral can redistribute intensity. A common unit phase multiplying the final Fourier amplitude on page 6 leaves its magnitude unchanged. The latter is a useful control. Specify the two phase functions before modeling the former.
3. **Track what survives.** [Figure 3](rainbow.pdf#page=11) motivates measuring the same feature at successive stages. Retain intensity as a function of angle and wavelength until the XYZ integrals. Compare sector shares in each wavelength slice, then in Y, and inspect chromaticity separately. A difference can survive in brightness alone. A simulated color image alone does not test human recognition.
4. **Use the medium as a separate option.** [Appendix C](Acousto__Optic-3.pdf#page=24) proposes a baseline, a logarithmic trend, a periodic gate in log frequency and a compression factor. The gate inserts a ladder by construction. Check for that pattern with the gate disabled before attributing it to the dynamics.

## Two short checks for later discussion

- [Page 26](rainbow.pdf#page=26) contains a useful golden-ratio relation. Requiring δ = 1/(1+δ) gives δ² + δ = 1. The printed [Appendix B.1](rainbow.pdf#page=49) equation 1/δ = δ instead gives δ² = 1. The ratio identity and the optical stability question need separate tests.
- Near 0.244 radians the [Appendix B.3](rainbow.pdf#page=50) expression arctan(sin(2θ)/(1+cos(2θ))) equals θ. The printed additive update therefore gives about 0.395 radians after one step from 0.244. In [TORMENT](../TriOcta_Lab/kernel_torment/core.py), θ_lock already serves as an angular offset in the height calculation. Its role there stays intact.

**Sources.** [Vesica diffraction](rainbow.pdf) uses Structured Recursive Geometry. The four October drafts use Structured Resonance Geometry. [First](Acousto__Optic.pdf) and [second](Acousto__Optic-1.pdf) have the same extracted text after whitespace normalization. The [25-page draft](Acousto__Optic-2.pdf) and [30-page draft](Acousto__Optic-3.pdf) carry the same Appendix C model comparison. These are related drafts of a proposal, not independent observations.
