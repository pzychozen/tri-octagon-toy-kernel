# 029 · Can color distinguish the two tetrahedral orientations?

24 December 2026 · [Notebook](../START_HERE.md) · [Color papers](../027_Color_and_Optical_Selection/README.md) · [Forward–backward recursion](../028_Forward_Backward_Recursion/README.md)

**Hilmir's direction** was to combine the color mathematics with the dual tetrahedra. This entry tests a specific way to do that. The choice of face, channel order, optical path scale and virtual detector below are proposals for discussion. The application, nested shells and kernel remain unchanged.

**Recommendation.** Keep a comparison of the two faces and a separate measure of interference in the return channels. Both can use saved states. The first asks what happens when we reverse the viewing geometry. The second measures what happens when paths arrive together. The smaller shell retains its original role.

![Two simulated fields and the change in their difference over time](Dual_faces.png)

**In the saved example**, the brightness difference at the marked point peaks early, at sample 7. The mean absolute difference in relative luminance is 0.05691 over samples 0–99 and 0.00001965 over samples 100–4999. The first 100 samples are an illustrative window. The result depends on the detector position. At the center the difference is always zero.

[All 5,000 samples](tetra_observations.csv) · [300 return-channel samples](return_interference.csv) · [Numerical checks](checks.json) · [Saved input settings](../TriOcta_Lab/runs/20261224-075609-de3726/config.json)

## 1 · Why the dual tetrahedra are useful

[Tri-Octagon §6.3](../001_TriOctagon/TriOctagon.pdf#page=9) relates the three representatives from the octagons to paired triangular openings. The [phase-locking paper, Appendix C.3](../006_Phaselocking/source/phaselocking.pdf#page=6) uses origin inversion. The [desktop mapper](../TriOcta_Lab/v40/dual_tetra_mapper.py) gives four explicit vertices and their negatives.

The [existing projection](../TriOcta_Lab/v40/su3_basis.py) uses normalized weights wⱼ = |Ωⱼ|² / K with K = Σ |Ωⱼ|². Since their sum is one, cᵤ = 1/√3 before the common display scaling, for nonzero, finite input. Conjugating Ω preserves the entire weight trajectory. A color rule based solely on the plotted coordinates could never tell these two phase histories apart.

For this test I retained the **complex** Ω before that projection. I used the face opposite the (+++) apex in the mapper. Along the local (1,1,1) direction its other three vertices form an equilateral triangle. Their paired vertices are the antipodes.

    A₁ = a( 1,−1,−1)     A₂ = a(−1, 1,−1)     A₃ = a(−1,−1, 1)
    Bⱼ = −Aⱼ              a = 1.5 in the mapper

One channel drives each vertex in the order shown. The apex has no emitter. Each face is evaluated separately. This is a three-point interference model. It uses the coherent-field idea of [the color paper, pp. 4–11](../027_Color_and_Optical_Selection/rainbow.pdf#page=4). A literal vesica transmission mask, a prism, a recursive phase rule and a material medium would each require further assumptions. No live camera angle enters this calculation. The local face normal and the coefficient axis u have distinct roles.

## 2 · An exact check at a selected direction

Let σ = +1 for A and −1 for B. With the same amplitudes and detector coordinates, use

    Iσ(q,λ) = |Σⱼ Ωⱼ exp[−i σ (λ₀/λ) q·Aⱼ]|² / (3K).

I chose λ₀ = 550 nm as a reference. The marked detector uses q₁ = π(0,1,−1)/(3a), giving phases (0, 2π/3, −2π/3) at λ₀. The perpendicular direction is q₂ = π(2,−1,−1)/(3√3 a). The picture uses q = xq₁ + yq₂. The coordinates are relative optical delays. The original plot variable s remains unidentified.

At the reference wavelength, let I₀ be the center value, and I_A and I_B the marked values. They are squared projections onto the three orthogonal Fourier modes, normalized by K. Expanding the three sums gives

    I₀ = |Ω₁ + Ω₂ + Ω₃|² / (3K)
    I₀ + I_A + I_B = 1
    I_A − I_B = 2 (C₁ + C₂ + C₃) / (√3 K)
    C = Im(conj(Ω₂) Ω₃, conj(Ω₃) Ω₁, conj(Ω₁) Ω₂).

The first line is exactly the retained squared-norm fraction of the normalized complete three-layer average from [entry 028](../028_Forward_Backward_Recursion/README.md), now allowing unequal amplitudes. The sum rule concerns three chosen observations at λ₀. It does not normalize all wavelengths and directions.

The [TORMENT source](../TriOcta_Lab/kernel_torment/core.py) already computes C as Z_chiral. [Paper G, Eqs. SA and W](../../../trioctagon-physics/papers/PAPER_G/v0.1.1/source/paper_g.tex) distinguishes C from its planar attachment W and retains Γ = (1,1,1)·C separately. Our marked contrast reads that complementary scalar up to normalization and sign convention. Γ here is a state observation, distinct from the earlier SRG coefficient 0.577 and the cubic J_eff. Reversing the order of the three labels reverses the handedness convention.

This is a channel-space identity. Calling the two faces long and short, identifying their weights with the FB populations, or inferring physical emission from this identity would require a new model.

## 3 · What survives color integration?

I held the normalized complex amplitudes fixed across wavelengths as an explicit toy assumption. At each detector position, the source is a 5800 K Planck spectrum as in the color paper. Integrate the intensity against that spectrum and the XYZ matching functions from 360 to 830 nm in 1 nm steps. A uniform transmission of one has Y = 1. Both fields use the same display exposure of 0.85, a direct XYZ to linear sRGB conversion, clipping and sRGB encoding, without white adaptation. Statistics use pre-display XYZ.

| Sample 7, t = 0.14 | Face A | Face B |
| --- | ---: | ---: |
| Reference intensity at 550 nm | 0.38468 | 0.49896 |
| Relative luminance Y | 0.37442 | 0.49577 |
| Chromaticity x | 0.27665 | 0.30813 |
| Chromaticity y | 0.29556 | 0.31942 |

Chromaticity differs as well as brightness. The sample was selected for its largest absolute Y separation in this run. It is an example, not an unbiased estimate of typical separation.

**Controls.** Conjugating the triad swaps the two fields. Equal phases give matching fields. A 120° winding puts all the reference weight on one face, and the opposite winding exchanges it. Under matched vertex weights the two images are 180° rotations of each other, so summing over a symmetric field erases the distinction. Comparing two re-aligned images would also erase it. Relative phase and a registered observation direction are essential.

## 4 · The forward–backward quantity worth keeping

[Patch §2](../028_Forward_Backward_Recursion/patch_one_Forward_Backward_recursion-1.pdf#page=3) and [the RSB channel step](../TriOcta_Lab/v40/rsb_model.py) add a new contribution to each existing return amplitude. Write (v, l, s) for the three arrays after U₊. The short return power immediately after mixing is

    ‖s + √β_S v‖² = ‖s‖² + β_S ‖v‖² + 2√β_S Re⟨s,v⟩.

The long return uses l and α_L. The last term measures interference. Its sign distinguishes reinforcement from cancellation at this stage. The inner product sums over the 12 phase and two helicity entries, before subsequent spectral dynamics, reinforcement, contraction and normalization. These intermediate powers are not probabilities.

I evaluated this decomposition on each saved RSB input, using its channel defaults α_L = 0.20, β_S = 0.10, θ = 0.35, ϕ = 0 and d_vis = 0.95.

| Return | Cross term at RSB step 0 | Positive steps | Negative steps |
| --- | ---: | ---: | ---: |
| Long | −0.009403 | 299 | 1 |
| Short | +0.040562 | 300 | 0 |

The first step illustrates opposite effects within a single update. The RSB run has its own 300-step clock. Linking via a summary of J does not pair its step 7 with trajectory sample 7. The useful common mathematics is addition of amplitudes before squaring.

## 5 · What to keep for the next decision

1. Offer the opposed fields with the center mode, signed contrast, chromaticity and a phase-reversal control. The early-time view matters. A late-time average can hide most of the difference.
2. Keep long and short interference terms in the RSB diagnostics. Compare across multiple seeds before deciding whether the observed sign pattern is repeatable.
3. To learn whether the dual geometry contributes more than a three-source array, use a single triangle with reversed detector direction as a control. It predicts the same result in this model. A distinct tetrahedral prediction needs an additional premise such as a specific apex contribution or a propagation rule from the original construction.
4. The most useful earlier source would specify how the channel order, phase and path lengths attach to the faces. A plotting script tying the original color sweep to a physical or geometric variable would also help. Neither is required to retain these checks.

## Reproduce

In Command Prompt, open this folder and run the following. These commands read the saved example and write only the notebook tables, checks and figure.

```bat
conda activate torment
set PYTHONUTF8=1
python -B compare.py
python -B figure.py
```

[Calculation](compare.py) · [Figure](figure.py). The stored Z vectors are initialized to zero in the first record. The comparison to stored Z therefore begins at sample 1. Recomputing C from Ω tests all 5,000 samples. The maximum discrepancy was below 10⁻¹⁵ for the identities in [checks.json](checks.json). The image uses a linearly interpolated color integral, checked against direct integration at both markers to 0.00002 in XYZ. Inputs are the saved seed 24 run at g = 0.6625, ε = 0.003 and λ_phase = 0. No scan or model refit was performed.

[Color matching data](CIE_xyz_1931_2deg.csv) · CIE 2019, Colour-matching functions of CIE 1931 standard colorimetric observer, International Commission on Illumination, Vienna. [DOI 10.25039/CIE.DS.xvudnb9b](https://doi.org/10.25039/CIE.DS.xvudnb9b) · [Original dataset](https://cie.co.at/datatable/cie-1931-colour-matching-functions-2-degree-observer) · [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The source CSV is unchanged. The derived color weights are integrated with the chosen illuminant under the same license. The conversion uses the [W3C CSS Color 4 sRGB equations](https://www.w3.org/TR/css-color-4/#color-conversion-code).
