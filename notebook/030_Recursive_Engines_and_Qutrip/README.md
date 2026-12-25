# 030 · The dual core, the six-state operator and the color experiment

[Notebook](../START_HERE.md) · [Previous optical comparison](../029_Dual_Tetra_Color/README.md) · [Numerical replay](transfer_check.csv)

The November 24 papers give the two triangles a computational role. **A corridor can retain its identity while amplitude moves between its two orientations.** This makes the author's November 20 idea of an oscillation precise in one particular model. It also tells us what an optical measurement would have to distinguish.

## 1 · What the geometry supplies

The 25-page file circulated as *Recursive Engines Across Scales* carries the printed title [Recursive Engines in Folded Tri–Octagon Geometry](<Recursive_Engines_Across_Scales__From_Vesica_Thermodynamics_to_QGS-1.pdf#page=1>). Both supplied PDFs are byte-identical to their copies in the local historical archive. The files are preserved here unchanged.

- [Pages 2–3 and 7–8](<Recursive_Engines_Across_Scales__From_Vesica_Thermodynamics_to_QGS-1.pdf#page=7>) describe one internal triangular aperture and three recurrent paths converging into a common region. The symbolic code is the pair (C,H). The criteria are a stable or cycling triple C and a slowly varying, nonzero memory H. The paper uses “qubit” here as a symbolic designation.
- [Page 10, §§4.1–4.2](<Recursive_Engines_Across_Scales__From_Vesica_Thermodynamics_to_QGS-1.pdf#page=10>) explicitly names A, B and C from the panel construction, and O as the limit of the RPCO focusing trajectory. It gives T₁ = {A,B,C,O}. The text describes a reflection across the central plane and the symbolic pairing (C,H) ↔ (C*,H). This is the historical passage we were looking for. O is a vertex in this description. Identifying it with the centroid of the regular pair would require another argument.
- [Appendix F, pp. 20–22](<Recursive_Engines_Across_Scales__From_Vesica_Thermodynamics_to_QGS-1.pdf#page=20>) introduces a regular pair by central inversion. Its axial projection has six outer points and two vertices projecting to the same center. In the [original 45° construction](../TriOcta_Lab/Triangles.png) a plane reflection keeps both transverse coordinates fixed, so the two projected base triangles coincide. Central inversion reverses both coordinates. These operations explain the different views. A coordinate construction carrying the earlier six panels into the regular eight-vertex pair remains open.
- [Appendix G, p. 23](<Recursive_Engines_Across_Scales__From_Vesica_Thermodynamics_to_QGS-1.pdf#page=23>) explicitly raises the question of what drives alternation. It proposes the sign of a sinusoidal curl term to select a tetrahedron away from its zeros. The second paper supplies another model in which both sectors can be populated simultaneously.

The six projected outer points provide a possible labeling by three antipodal pairs. The six complex amplitudes are coordinates of a state. A particular spatial registration of the labels to openings or vertices still needs an explicit convention.

## 2 · How the meaning of memory changes

| Role | Chamber description, pp. 4–8, 16–18 | Six-state operator, pp. 3–6 |
| --- | --- | --- |
| RPCO | Focus inward toward the aperture | Preserve the symmetric part and scale its complement by 0.382 |
| TGMO | Tangential transport with memory modulation | Apply corridor and helicity phases |
| Flip | Appendix G proposes a sign selection | Mix + and − at each fixed corridor index |
| REFU | Diffusion, drift and feedback coupled to a carried memory field | Multiply symmetric components by exp(0.577) and the complement by exp(−0.423) |

The distinction matters for the history of NGI. In [equation (10), p. 5](<Recursive_Engines_Across_Scales__From_Vesica_Thermodynamics_to_QGS-1.pdf#page=5>), memory has its own evolution,

    dH/dt = η ∫ u(r,t) w(r) d³r − κH.

Choosing w concentrated near the throat gives recent visits more influence than distant ones. Two histories reaching the same u can carry different H. In the [six-state description](<Recursive_SRG_Evolution_qutrip_opperator_dual_core_geometry_computational_interpretation-1.pdf#page=6>), the fixed REFU matrix uses the current amplitudes. There is no independently updated H in those six numbers. A test for reinforcement by past visits should specify which model carries that information.

## 3 · What actually returns after three steps?

[Recursive SRG Evolution, §§2–3](<Recursive_SRG_Evolution_qutrip_opperator_dual_core_geometry_computational_interpretation-1.pdf#page=3>) orders the basis as (0+,1+,2+,0−,1−,2−). Each row contains three corridors, each column a helicity pair. [Figure 1 and Figure 2, p. 26](<Recursive_SRG_Evolution_qutrip_opperator_dual_core_geometry_computational_interpretation-1.pdf#page=26>) show the grid and the projected pair. Within each row the symmetric core is the equally phased sum divided by √3. The full core projector has rank two.

The [accepted mathematical bridge, F1–F7](../../../wt-swct-pub01/SRG_REDISCOVERY/FINAL_MATHEMATICAL_BRIDGE/publication/v0.1/SRG_FINAL_MATHEMATICAL_BRIDGE_v0.1.md) fixes the ordering. Its local copy matches the accepted source manifest entry SRC-272b88a612f9. With the rightmost factor acting first,

    U = REFU · TGMO · flip · RPCO = B ⊗ A
    B = exp(−iα σz) exp(−iβ σx)
    A = R Z C
    q = exp(−0.423),  r = exp(0.577),  c = 0.382
    f₀ = (1,1,1)/√3,  p = f₀ f₀†,  ω = exp(2πi/3)
    Z = diag(1,ω⁻¹,ω⁻²),  fⱼ = Zʲ f₀
    R = q I + (r−q)p,  C = c I + (1−c)p
    α = 2π × 0.244,  β = π × 0.244

Here C denotes the compression matrix. The earlier code triple C belongs to the chamber description. Following the corridor action gives

    f₀ → q f₁,    f₁ → qc f₂,    f₂ → rc f₀
    A³ = D I,     D = rq²c² ≈ 0.111506840437
    U³ = D (B³ ⊗ I).

Three steps restore the corridor direction. The raw norm is multiplied by D and the helicity factor still evolves. Consequently every third raw state decays in norm at this fixed parameter set. A normalized return by itself gives no evidence for a unique attracting ray. Appendix C.4 explicitly renormalizes the display.

**Concrete test.** Start in |0,+⟩ with the printed flip enabled. After three steps the normalized probability of corridor 0 is 1. Within it the split is **52.1678% + and 47.8322% −**. The same corridor can contain both orientations. This is a direct way to separate the question “where did it return?” from “which way is it oriented?”

## 4 · What TriOcta Lab can already measure

This comparison uses the [existing observer](../TriOcta_Lab/OBSERVATIONS.md) in its recorded channel order at 550 nm, y = 0 and x = 1 for both faces. For a nonzero triad v, let x̂ = v/‖v‖. The three intensities are

    center = |f₀† x̂|²,    Face A = |f₂† x̂|²,    Face B = |f₁† x̂|².

The proof is in the three phases. The A detector multiplies the channels by (1,ω⁻¹,ω⁻²), precisely the row √3 f₂†. B reverses those phases. The center adds all channels equally. These three Fourier energies sum to one. This is an identity for the selected virtual detector and wavelength. It does not extend automatically to integrated color.

For a six-state comparison one can sum each mode's power over the two helicities and divide by the total raw squared norm. That makes the center exactly the normalized symmetric-core weight. This is a proposed comparison of intensities, distinct from coherently extracting a native initial state with an eigenbra.

| Balanced start, transfer step | Center | A | B |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 0 | 0 |
| 1 | 0 | 0 | 1 |
| 2 | 0 | 1 | 0 |
| 3 | 1 | 0 | 0 |

**The decisive control is to disable the flip.** The same center → B → A → center cycle remains, even when the entire state stays in positive helicity. With the flip enabled, the two sector populations change and the optical cycle remains identical. A change of preferred optical face alone cannot demonstrate a helicity exchange. Conversely, the localized start at step 3 has equal Fourier energies of 1/3 while its helicity split is 52.17/47.83.

The later vesica preparation assumes a uniform area budget, equal coherent corridor response, no helicity mixing or phase imprint at the boundary, and a permitted zero input. Its nonzero extracted triad lies on a Fourier line. The optical ratios discard the common magnitude carrying the aperture gain. Preserve raw norm and the preparation count when asking what the aperture contributed. Native evolution after preparation, the v4.0 downstream RSB record, and the two visual shell sizes are separate from this six-state clock.

## 5 · Replay and small source discrepancies

The [replay table](transfer_check.csv) includes both starts (localized |0,+⟩ and balanced |S,+⟩), flip disabled and enabled, and steps 0–6. Raw norm is retained, while the other columns use normalized powers. The optical columns combine sector powers as specified above.

- The first computation acted on each of two rows with the partial projection, mixed same-index pairs, applied the diagonal phases, then applied the exact projector exponential. The independent comparison used powers of the matrix from [fixed_november_srg](../../../wt-swct-pub01/kernel_physics/srg.py), replacing its helicity rotation by the diagonal helicity phase only for the disabled control. All 28 rows agreed to within 2 × 10⁻¹⁵ in absolute value.
- Across all 5,000 samples of the [saved seed 24 run](../TriOcta_Lab/runs/20261224-075609-de3726/config.json), [the lab observer](../TriOcta_Lab/observations.py) and direct Fourier energies agreed to within 10⁻¹⁵. This checks the measurement identity. The saved trajectory itself follows the native nonlinear dynamics.
- [Page 9](<Recursive_SRG_Evolution_qutrip_opperator_dual_core_geometry_computational_interpretation-1.pdf#page=9>) shows the localized corridor returning in row 3. Its text says two steps. For the no-flip control, the printed corridor-0 weights at steps 1 and 2 are 0.803 and 0.881. The ordered matrices give 0.877971 and 0.796632. [Page 10](<Recursive_SRG_Evolution_qutrip_opperator_dual_core_geometry_computational_interpretation-1.pdf#page=10>) gives the correct rounded step-3 split. [Appendix M, p. 44](<Recursive_SRG_Evolution_qutrip_opperator_dual_core_geometry_computational_interpretation-1.pdf#page=44>) gives a fully positive step 3 under the stated full settings. These tables cannot all describe the same evolution. The replay follows the operator definitions and the later verified implementation.
- [Appendix C, pp. 23–25](<Recursive_SRG_Evolution_qutrip_opperator_dual_core_geometry_computational_interpretation-1.pdf#page=24>) prints the flip factors in the opposite tensor order to the listed basis. Acting at fixed k as specified in §3.3 pairs entries (0,3), (1,4), (2,5) with zero-based indices. This gives flip ⊗ I₃ in the listed order.

**For a later experiment** I would show the three Fourier powers, two helicity totals and raw norm together, with one switch for the flip. These are sufficient to distinguish a corridor return, a helicity exchange and an overall loss of amplitude in this historical model. The present review leaves TriOcta Lab, TORMENT, the accepted reference, and all existing runs unchanged.
