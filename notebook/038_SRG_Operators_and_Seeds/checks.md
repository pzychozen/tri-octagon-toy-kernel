# 038 · Corrections, versions and reproducible checks

[Main findings](README.md) · [All nine source hashes](sources.csv) · [38 ZIP member checks](archive.csv) · [Operator results](operator_results.txt)

The [January paper](originals/refu__rpco__tgmo-1.pdf) and [March paper](originals/SRG_paper.pdf) have different state spaces. Both PDFs and both January numerical modules matched the corresponding local research copies byte for byte. Every member of [the March ZIP](originals/simulations.zip) matched [R0's March directory](../../../trioctagon-physics/SRG_REDISCOVERY/R0_SOURCE_RECOVERY/selected_sources/MARCH_19023429). The supplied [Streamlit interface](originals/app%281%29.py) differs from the [earlier grid interface](../../../trioctagon-physics/SRG_REDISCOVERY/OPERATOR_COMPOSITION_01/inputs/review_package/sources/app.py). It includes [constant selection](originals/constants.py) and [three probes](originals/probes.py). The [supplied description](originals/README.md) explains the January grid. All nine files are preserved in originals.

## A. Which operations correspond?

| Source | Incoming state and action |
| --- | --- |
| [Local TORMENT core](../../../kernel_torment/core.py), lines 11–62 | Three complex channels. A simultaneous onsite plus graph prestage, including configured delta, precedes the harmonic-three kick. The recovered implementation also exposes optional noise. |
| [November SRG replay](../TriOcta_Lab/srg_replay.py), lines 14–42 | Six complex amplitudes. RPCO mixes corridors, the flip mixes helicities, TGMO supplies phases, REFU scales two complementary subspaces. |
| [RSB](../../../kernel_TO/rsb_model.py), lines 300–316 | The source calls its channel gain and loss REFU-like. It applies the amplitude gains exp(−η/2) and exp(γ/2). |
| [January TGMO](originals/tgmo%281%29.py) and [REFU](originals/refu.py), paper §§2–5 | A 2D or 3D real field. Add a weighted lattice difference and an optional injection from the same input. Multiply by scheduled gain. Optionally apply pointwise RPCO. |
| [March Tower II](../../../trioctagon-physics/SRG_REDISCOVERY/R0_SOURCE_RECOVERY/selected_sources/MARCH_19023429/srg_golden_tower_II.py), lines 31–254 | Moving points and scalar resonance. Select neighbors, move positions, mix amplitudes with assigned drives and extra frequency terms, apply H, fuse positions by band, apply signed RPCO and add position noise. |
| [March collision](../../../trioctagon-physics/SRG_REDISCOVERY/R0_SOURCE_RECOVERY/selected_sources/MARCH_19023429/srg_breathing_collision.py), lines 39–222 | Uses the assigned sine drives, band centers, signed clipping and a bound computed from incoming resonance. It omits Tower II's extra mixing. These positions have no toroidal wrap. |

**Exact linear correspondence.** Let J be the 3×3 all-ones matrix, I the identity, P = J/3 and D = J − 3I. For three periodic θ sites and a field constant along φ, January TGMO is D/a². For a = 1 this is exactly the matrix called L in the kernel. Apply the real stencil to real and imaginary parts separately. The correspondence concerns the spatial term, with matched scale Δt/a² = g. The input sizes selectable in the historical interface start at 64. The three-site reduction is a mathematical restriction tested with the underlying routine.

The November matrices also satisfy

    C = (1 − 0.618) I + 0.618 P = I + (0.618/3) D
    R = exp(0.577) P + exp(−0.423)(I − P)
      = exp(0.577) I + [exp(0.577) − exp(−0.423)] D/3.

The pure graph update I + gD leaves the common component unchanged and multiplies both contrast components by 1 − 3g. At g = 2/3 this factor equals −1. The onsite term and phase update still matter for the whole kernel. This calculation alone gives no full-model stability threshold.

In a nonzero helicity row the November TGMO multiplies the three entries by exp(∓2iβ) times 1, exp(−2πi/3), exp(2πi/3). Cubing the unit phase factors leaves exactly exp(∓6iβ). [Checks](operator_check.py) cover the matrix identities, 128 six-state inputs, 256 nonzero prestages, the default grid's first step and the 1,141 reset readings. The compass projection uses c = 1 with radians. A general real grid value need not be an angle. Arbitrary noninteger c may make a wrapped angular measurement depend on the chosen representative.

## B. The two compression laws

January §2.2 distinguishes two maps. Put u = |x| + ε and B(u) = min(exp L, max(exp(−L), u)). By symmetry of the clipped log interval,

| Input | Paper mode | Signed mode |
| --- | --- | --- |
| x > 0 | B(u) | B(u) |
| x = 0 | 1 | 0 |
| x < 0 | 1/B(u) | −B(u) |

[Examples at L = 9, ε = 10⁻⁹](branches.csv). March Eq. 2 puts the sign outside the exponential and omits ε. Its following reciprocal statement and §3.2 instead describe the other branch. The unregularized printed log is undefined at zero. Even the reciprocal branch sends −0.5 close to +2, outside (0,1). A positive ε also changes the interior mapping by ε in magnitude for the signed branch. The entire positive line is therefore not a set of exact fixed points.

The March lock-analysis script contains both functions. Seed Explorer, Infinity, condensate breaking, Tower I, Tower II and the collision script apply the signed law. Seed Explorer accepts a mode keyword but its body always uses the signed formula. The fact that both modes agree on positive input explains how incompatible descriptions can coexist in some outputs.

### January reporting details

- The source H(t) is a prescribed sum of decaying functions. Its gain uses the input time nΔt. The app's row n records the gain **from** that state. The gain **into** state n used (n−1)Δt. With default settings at step 10 the values are 1.406148 and 1.416448 respectively.
- The app compares with the previous diagnostic sample. With its default stride of ten, RMS at 10 against 0 is 520.245. RMS at 10 against 9 is 133.354. The storage path should label the comparison interval.
- The optional saturation flag checks approximate uniformity. A uniform field of 0.5 triggers it without clipping. Track preclip floor and cap crossings separately. The interface disables this flag.
- Entropy uses unweighted rfft2 bins. A full-spectrum entropy needs the omitted conjugate bins represented with their multiplicity. The radial checkbox has no effect on the app's 2D initializer.
- In the supplied interface all three selectors default to the first item, √2. The legacy fingerprint column copies A. Reproducing the original §5.6 fingerprint requires c = 1, absent from the dropdown. The helper corr_pair returns a scalar product. A correlation requires a series and explicit centering.

## C. March numerical corrections

### Seeds and groups · §§4–6

The size sweep in [Seed Explorer](../../../trioctagon-physics/SRG_REDISCOVERY/R0_SOURCE_RECOVERY/selected_sources/MARCH_19023429/srg_seed_explorer.py), lines 387–446, uses R initially in [0,0.1], five trials at each N from 3 to 50, and 15 updates. All 48 rates in minimal_seed_conditions.csv are zero. The stated 8–10 threshold for [0,0.3] cannot be inferred from that experiment.

There is also an upper bound. In exact arithmetic with finite positions and defined normalized weights, resonance exchange is 0.85 times the current value plus 0.15 times a weighted mean. The normalization samples H(0) = 4.5. A bound on |H(p)| is

    Eₚ = 2 exp(−0.5p) + exp(−0.3p) + 1.5 exp(−0.7p) + exp(−0.4p).

Starting with M₀ = 0.1, an upper envelope that includes the signed floor and ε is

    Mₚ = max(exp(−9), 1.001 [1 + 0.05 Eₚ / 4.5] Mₚ₋₁ + 10⁻⁹).

Direct evaluation gives M₁₅ ≈ 0.112577, below the required strict 0.15. The position noise can alter neighbors but the convex averaging argument still applies. This explains the zeros for this initialization without assigning a critical N.

At fixed N = 20 the upper endpoints 0.23, 0.25, 0.27 and 0.29 give 1, 2, 4 and 5 successes out of five respectively. The same trial seeds are reused. The two-cluster distance test labels 14/15 merged, one independent. A separate competition initializes a chosen amplitude ratio between two glyphs. It does not measure a threefold growth-rate advantage for a larger cluster.

[Infinity](../../../trioctagon-physics/SRG_REDISCOVERY/R0_SOURCE_RECOVERY/selected_sources/MARCH_19023429/srg_infinity.py), lines 139–142 and 245–300, records **maximum** absolute R = 0.176329 at pass 200. The mean absolute R = 0.151203, signed standard deviation = 0.020442 and variance ≈ 0.00041787. The table ends there. This record cannot demonstrate uniformity below variance 10⁻⁶ or an infinite-time limit. The dark-to-matter energy ratio there is about 0.00371%. The code averages individual 1/(1 + speed) values, which generally differs from applying that expression once to mean speed. The H-off drift compares passes 50 and 100 of one trajectory with H already small at the switch.

[Universe](../../../trioctagon-physics/SRG_REDISCOVERY/R0_SOURCE_RECOVERY/selected_sources/MARCH_19023429/srg_condensate_breaking.py), lines 677–740, places six groups around ±8 on the three axes, the vertices of an octahedron. It samples 20 positions around each center and initial amplitudes in [0,0.3]. The six origins are supplied by construction. The final saved row reports ten spatial and four resonance clusters by its own detectors. None of these counts alone shows spontaneous emergence of six groups. This geometry is relevant to the dual-tetrahedra view as a possible observation, with no assumed historical mapping.

### Frequencies · §§3, 7–8

- πeφ ≈ 13.81758023, ζ(3)/(πeφ) ≈ 0.0869947475 and 1/(πeφ) ≈ 0.0723715718. Eq. 12 uses the older odd-zeta index shifted by one. At tower n = −1 the argument is 1, a pole. The code only evaluates the formula above 1.01. There are 45 predictions and 45 blanks in 90 rows. Its measured lock-time filter retains 44, giving r = −0.16013. No independent measured γ column is present.
- The reported 0.12% is an average over the saved predictions with n ≥ 3. The deviation at n = 3 is 0.20084%. Eq. 13 gives 1.44042 φ-steps per octave. A single φ ratio spans 12 log₂φ ≈ 8.3309 twelfths of an octave. The printed 17.29 inverts that conversion.
- The height table has 30 rows up to 20 bands. The width table has 25 rows up to 12 bands. All report survival on the tested grid using a band mean above 0.01. The assigned frequencies remain fixed in code. The spectral test for additional peaks is a separate finite-window measurement.
- The eight heartbeat rows split 2 and 6 at 0.005 and 0.095 cycles/pass. These are bins 1 and 19 of 200 samples. The reported 57% uses sample standard deviation. The collision source explicitly drives four frequencies near 0.09320, 0.15080, 0.24400 and 0.39480. Their nearest bins in a 350-pass window are 0.09429, 0.15143, 0.24286 and 0.39429, matching four peaks in Table 2. An imposed drive is an available explanation. The saved dominant_freq field actually takes the first detected peak in frequency order.
- The phase comparison in lines 254–259 subtracts phases at different dominant bins and sometimes different window lengths. Its subsequent correlation uses passes 101–200. It gives no time of first synchronization. The ratio in lines 610–613 divides early by late standard deviations. It does not measure a settling time. Its correlation with |ΔL| is −0.42465.

## D. Prior work and scope of this entry

The [R2 router](../../../research_reference/TRIOCTAGON_RESEARCH_MANUAL_01_R2/accepted/candidate_atlas/QUESTION_TO_SOURCE_ROUTER.md), [claim atlas](../../../research_reference/TRIOCTAGON_RESEARCH_MANUAL_01_R2/accepted/candidate_atlas/CLAIM_ATLAS.json) and [question register](../../../research_reference/TRIOCTAGON_RESEARCH_MANUAL_01_R2/accepted/candidate_atlas/OPEN_QUESTIONS_AND_RESOLVED_GAPS.md) distinguish SRG-GRID, SRG-BRIDGE, VOL-II and VOL-III and retain the provenance limitations in Q12, Q13 and Q20. The signed-grid results have their own parameter restrictions. The glyph experiments are historical branches.

The [operator lineage](../../../trioctagon-physics/SRG_REDISCOVERY/EQUATION_OPERATOR_LINEAGE_01/MATHEMATICAL_LINEAGE_REPORT.md) already separates the sign conventions and assigned γ values. [R0](../../../trioctagon-physics/SRG_REDISCOVERY/R0_SOURCE_RECOVERY/SRG_R0_REPORT.md) already identifies the maximum-versus-uniform discrepancy. [R1](../../../trioctagon-physics/SRG_REDISCOVERY/R1_CLIPPING_AND_SPECTRAL_AUDIT/SRG_R1_REPORT.md) already tests two Tower II seeds for 600 passes and finds inactive clipping and window-sensitive low peaks. [R3](../../../trioctagon-physics/SRG_REDISCOVERY/R3_TRANSIENT_H_AND_SYNTHESIS/SRG_R3_REPORT.md) separates H from other forcing. [Volume II](../../../trioctagon-physics/SRG_REDISCOVERY/PAPERS/SRG_LOCAL_GEOMETRY_AND_RESONANCE_SIM04_SIM05/publication/v0.1.1/manuscript.tex) treats local groups and normalized amplitude. Those results are credited here as earlier work.

The new local tests concern the exact compass projection, the size-sweep bound and the **separate collision source**. See [replay and controls](collision_check.py). Original post-merge outcomes agree with the ten archived final means to within 2 × 10⁻¹⁶ and with six archived correlations to within 2 × 10⁻¹⁴. These are summary checks. No claim is made to have recovered every intermediate historical state. The frequency and seed checks use the supplied tables. I did not rerun every driver or launch Streamlit.

To reproduce from this notebook directory in Command Prompt with the local workspace intact, use

    conda activate torment
    python -B operator_check.py
    python -B collision_check.py
    python -B figures.py

The scripts write only this notebook's derived tables and figures. The collision script requires the matching local R0 member and checks its hash before using the reviewed numerical excerpt. The local sine control changes only the indicated factor on a separate copy. The original research, application, accepted package and kernel remain unchanged.
