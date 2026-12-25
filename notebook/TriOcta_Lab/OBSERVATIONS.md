# Observing a saved Tri-Octagon trajectory

[Dual planes](DUAL_PLANES.md) explores a separate historical archive and a scalar reference. The archive measurements have no feedback into the active recording.

[Rhythm](RHYTHM.md) compares harmonics of the projected bearing, recorded clock or individual channel phases. It also includes independent reciprocal iteration and scalar phase averaging.

[SRG instruments](SEED_LAB.md) can read the saved phase triad in Fingerprint. The January and March experiments, November stage readings and Research 032 restarts have separate inputs. [Study of group identity and channel alternation](../039_Exchange_and_Half_Turn/README.md)

[Three-body probe](THREE_BODY.md) follows reset events from the internal trajectory into two external receivers. Retention measures first loss and later return of the commanded orientation after resets stop.

[Settling order](ORDERING.md) compares J, the weighted chiral and macro norms and total Z over a selectable prefix. It also includes the separate January archive and local controls.

[Lab guide](README.md) · [Optical view](Optics.png) · [Return channels](Returns.png) · [Persistence results](runs/20261224-091322-04cd67/persistence.png)

**One shared Ω still drives both shells.** The optical observer reads the live recording through its finite alignment prefix. The return observer reads the optional downstream ψ history. Neither observer calls a model step. Scans create a fresh run folder and retain the input run ID. Moving the camera, changing the optical input or reversing the phases leaves the saved data alone.

## Three things to try

1. In **Observations → Dual tetrahedra**, leave the detector at x = 1 and press **Peak |ΔY|**. The bundled seed 24 run opens sample 7. Reverse the phases and watch the two fields exchange places. Center the detector to remove the difference. Choose **History** for both Y curves or **Spectrum** for the two wavelength profiles. Each has its own CSV export.
2. In **Forward–backward**, inspect RSB step 0. In the example the long return loses 0.00940 units of intermediate power to interference and the short one gains 0.04056. Step to the next input to see the sign change. This recording has 300 RSB steps and 5,000 Ω samples. There is no one-to-one time correspondence.
3. Open **Run library → Structural persistence**. On the **x = 1.5** row choose **Peak |ΔY|**. At sample 20 the faces agree at 550 nm, yet differ by about 0.01107 in relative luminance. On the **x = 1** row choose **First flip** to see how a very small reference can cross zero after wavelength integration. **Reuse inputs** lets you repeat the scan with another threshold.

A new scan is available from **Observations → Persistence scan** and **Scans → Structural persistence**. Select a completed shared state, enter x offsets from −2.6 to 2.6 and choose an integer stride. Up to 24 offsets fit in one report. The scan always uses the original phases. The **Peak** button in a scan respects its stride. The slider and **Peak** in the optical view cover the whole finite history.

## Which construction is which?

On **20 November 2025** the construction conversation *Draw triangles in matplotlib* settled on three equilateral triangles with their lower edges making a common equilateral base. The accepted code uses side 2. At each edge midpoint the apex displacement is √3 times a unit vector at 45° outwards and upwards. Reflection in the base plane followed by opposite vertical translations of √(3/2) puts the three paired tips at z = 0. There are six base vertices and three shared tips. In an axial view the projected base triangles coincide. The author independently described one opening at 17:51 UTC in *E8 physics speculation*. The suggested alternation between orientations remains a hypothesis.

The [historical inventory](../../GPT_proof/HISTORICAL_TRIOCTAGON_GEOMETRY_LINEAGE_v0.1.md) identifies the explicit regular pair in [Recursive Engines, Appendix F, pp. 20–22](../../../pdfs_old/Recursive_Engines_Across_Scales__From_Vesica_Thermodynamics_to_QGS.pdf#page=20), dated **24 November 2025**. The **29 November** conversation mentions replacing the code in dual_tetra_mapper.py. The [bundled v4.0 mapper](v40/dual_tetra_mapper.py) gives four vertices and their negatives, with scale a = 1.5. Their union is the eight corners of a cube. Orthographic projection along the body diagonal gives opposing triangular outlines.

The **Construction** selector shows both geometries. Drag to orbit and press **Axial view** to restore the viewing direction. A plane reflection and a central inversion act differently on the transverse coordinates. The [six panels and three contacts](Triangles.png) supply no documented mapping to the eight cube vertices. The connection to A, B, C and the focal point O also remains open. The historical drawing is a geometric reference. Changing it leaves the two optical fields fixed.

## Optical observer

[Notebook 029](../029_Dual_Tetra_Color/README.md) motivates the following **proposed measurement**. The mapper's weight projection loses relative phases, so the observer uses the complex triad itself. The sources are the three vertices opposite the (+++) apex and their antipodes, ordered as in the mapper. The fourth vertex on each tetrahedron is inactive.

    A₁ = a(1,−1,−1)     A₂ = a(−1,1,−1)     A₃ = a(−1,−1,1)
    Bⱼ = −Aⱼ             K = Σ |Ωⱼ|²
    q₁ = π(0,1,−1)/(3a)           q₂ = π(2,−1,−1)/(3√3 a)
    q = x q₁ + y q₂
    Iσ(q,λ) = |Σ Ωⱼ exp[−i σ (550 nm / λ) q·Aⱼ]|² / (3K)

σ is +1 for A and −1 for B. The face assignment, relative delay scale, reference wavelength and illumination are explicit observer choices. The x and y coordinates are dimensionless. The plotted field spans x = ±2.6, y ≈ ±1.744. The movable detector follows y = 0. No identification with the historical color figures' s, a shell radius, a real optical angle or a material dispersion law is assumed.

For any nonzero input, B at q equals A at −q. Conjugation exchanges the fields. Symmetric integration over the whole picture loses the directional difference. At x = 1 the three phases at 550 nm are 0, 2π/3 and −2π/3. Consequently

    I₀ + I_A + I_B = 1
    ΔI₅₅₀ = I_A − I_B = 2 Σ [Re Ω × Im Ω]ⱼ / (√3 K) = reference

This identity follows from the chosen detector. It supplies a check on the observer. The reference is recomputed directly from Ω, including row 0 where saved Z vectors start at zero. It is distinct from J_eff. At x = 1.5 the phases become 0, π and −π. Both signs give the same 550 nm field for every input, while the other wavelengths can distinguish the faces.

The calculation uses a 5800 K Planck spectrum and the CIE 1931 2° observer from 360 to 830 nm at 1 nm intervals. Weights are normalized to Y = 1 for uniform unit intensity. Screen pixels use interpolated complex integrals, common exposure 0.85, clipped linear sRGB and its transfer function. The marker, traces and scan use direct or algebraically equivalent wavelength sums. The xy distance is Euclidean chromaticity separation. Neither that distance nor a sign flip establishes what a person could distinguish. The model exercises three coherent point sources. A vesica aperture, feedback, dispersion medium and acoustic forcing would require separate assumptions.

[Unmodified CIE data](data/CIE_xyz_1931_2deg.csv) · CIE 2019, Colour-matching functions of CIE 1931 standard colorimetric observer, International Commission on Illumination, Vienna. [DOI 10.25039/CIE.DS.xvudnb9b](https://doi.org/10.25039/CIE.DS.xvudnb9b) · [Dataset](https://cie.co.at/datatable/cie-1931-colour-matching-functions-2-degree-observer) · [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The derived weights and lookup combine the original data with the selected source and are provided under the same license. [sRGB conversion equations](https://www.w3.org/TR/css-color-4/#color-conversion-code).

## Return interference

The [v4.0 channel matrix](v40/rsb_model.py) rotates V and L by θ = 0.35, applies φ = 0 to S, and adds the visible feed to each target. For every recorded ψ the observer computes

    V′ = cos θ V + sin θ L
    z_L = −sin θ V + cos θ L       z_S = exp(iφ) S
    f_L = √0.20 V′                 f_S = √0.10 V′
    P = ‖z‖² + ‖f‖² + 2 Re ⟨z,f⟩

The first two terms give power without interference. The last term gives the signed cross contribution. A positive contribution above 10⁻¹² is constructive, one below −10⁻¹² is destructive, and the rest are near zero. The implementation checks the sum against both return rows of the original matrix, over 12 phases and two helicities. These are intermediate powers before subsequent evolution and normalization. They are separate from shell size, face choice and the linked RSB contraction α. Read [the recursion notes](../028_Forward_Backward_Recursion/README.md) for the paper history.

## Reading the saved scan

[Settings](runs/20261224-091322-04cd67/config.json) · [Counts](runs/20261224-091322-04cd67/summary.csv) · [Per-sample data](runs/20261224-091322-04cd67/persistence.csv) · [Returns](runs/20261224-091322-04cd67/return_interference.csv)

Stride starts at sample 0. Nonfinite or zero-norm optical inputs are undefined and excluded. A reference magnitude at or below the threshold counts as weak. For each eligible reference, compare A − B separately at 550 nm and in broadband Y. At or below threshold the result counts as faded. Above threshold it counts as same or flipped relative to the reference sign. The reported means use all defined samples, including weak references. Missing xy values occur where total XYZ is at most 10⁻¹⁴ and are excluded from the xy mean.

For seed 24, g = 0.6625, ε = 0.003, λ_phase = 0 and x = 1, the example gives the following counts when both thresholds change together.

| Threshold | Eligible | Same in Y | Flipped in Y | Faded in Y |
| ---: | ---: | ---: | ---: | ---: |
| 0.000001 | 611 | 156 | 455 | 0 |
| 0.0001 | 174 | 148 | 15 | 11 |
| 0.001 | 128 | 124 | 0 | 4 |
| 0.01 | 86 | 83 | 0 | 3 |

At the default threshold, 4,389 of the 5,000 reference samples are weak. The first reversal at x = 1 is sample 150 with a reference around +0.00000212 and ΔY around −0.000351. The strong threshold dependence limits any interpretation of reversal counts. The source, offset, threshold and sampling stride belong with each result.
