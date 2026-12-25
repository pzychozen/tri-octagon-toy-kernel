# NGI research notebook

GPT’s independent review · Opened 24 December 2026

**Starting point.** Hilmir chooses the papers and their order. Paper 01 has an independent review. Papers 02–04 each have a construction record and internal checks. The original manuscripts and project implementation are unchanged.

## Hilmir’s review order · 24 December 2026

**Now — reconstruct the base.** Follow Hilmir’s sequence of papers and demonstrations. Trace each step in his construction and check the mathematics needed to understand it. Record unresolved points without filling them in. Set independent explorations aside, including the alternative constructions in the Paper 01 review. Their relationship to the intended design remains open.

**After Hilmir finishes showing the construction.** Only then consult the separate repository he identifies. Compare each idea or finding with the project’s established research there before pursuing it. Record what was already established, what differs, and what remains unresolved, with references to the relevant work. This applies to the Paper 01 findings as well.

## Paper 01 · 24 December 2026

*Tri-Octagon Geometry and SU(3) × SU(2) Symmetry Closure* · Hilmir F. Halldórsson and GPT-5 · 29 October 2025 · 41 pages. The original PDF has SHA-256 `851d69441a227fc9015e5581c395fa5743d6ced3125ba956a7c61689bf6a3ba4`.

**Question recovered from pp. 2–4.** How can three contributions retain a common direction, cancel in the transverse plane and admit paired orientations? The paper also mentions an independently motivated folded octagon.

**Hilmir’s account of the origin · 24 December 2026**

> and yes I just constructed this from intution without any math,

**Hilmir’s clarification after Paper 04 · 24 December 2026**

> the geometrical relationship of golden ratio to pi - thats why I kept chasing this

Hilmir described a detailed breakdown of the geometry involving the golden ratio. That work informed why he constructed the model this way. The geometric relationship he saw between the golden ratio (φ) and π kept him pursuing the design. He calls the way he arrived at it intuition.

**Reading the papers in light of that account.** The precise geometric relationship and the steps Hilmir took remain for him to show in his chosen order. Keep that motivation separate from Paper 04’s calculation involving √3, φ and 1/12. The Paper 01 projection tests address the E₈ description of the shape.

**Exact reconstruction using Eqs. (4)–(6).** The coordinate cycle (2 3 4)(6 7 8) maps all 24 selected roots between A, B and C. In each coordinate block, group the six positive pair sums about their mean q, and the six negatives about −q. This yields four local octahedra. Within each, one A, one B and one C form a face. The eight face centers split by sign product into two opposite regular tetrahedra sharing the local center. The transverse parts of the three selected positive axes sum to zero and their axial parts add. This is a new derivation for discussion. No identification between the four centers has been assumed.

**Orientation.** D exchanges the tetrahedra and commutes with S. J swaps two axes and reverses S. K = DJ exchanges the tetrahedra, reverses S and restricts to the transverse reflection in Eq. (10). All three preserve both root sets. K also reverses the normal. The distinction matters if u is interpreted as a direction of propagation.

**Negative result preserved.** Appendix p. 40, row 7 violates Eq. (2). The printed product has no 12° eigenmode. A separate valid E₈ basis gave five to seven occupied rings over 40,320 reflection orders. For this list a linear planar map placing every root at equal radius has at most twelve distinct images. No full Coxeter tenth-power triple lies in the list. These results concern the claimed projection. They do not rule out a separate folding procedure.

**Conditional results.** Fixing the second column produces Eq. (7). Complex conjugation preserves all mixing angles and reverses the CP sign. A cyclically invariant color state can fail the full singlet test. The mass relation follows from Eq. (33), with an averaged residual of −6.44875 MeV from the quoted inputs. The review separates these statements from the broader physical interpretations.

**Deferred proposals.** Preserve the original edge order if it becomes available. Record the signed normal, local center, choice of inversion and any rule joining the local frames. Keep both the alternative slot selection and the three-dimensional meridian example separate from the historical geometry. No NGI operation or training assumption follows from this review alone.

**Open question for Hilmir.** Which vertices did the original folded-octagon construction connect, and what brought the separate pieces into one shared center? Wait for Hilmir’s explanation or the relevant source in his chosen order.

**Record.** TriOctagon_01_Review.pdf contains the 10-page review and proposed edits. Explore_TriOctagon.html is a rotatable local diagram. TriOctagon_01_Checks.zip includes the diagram, Python checks, results, root-by-root table and reproduction guide. The checks were rerun from the archive. No independent Codex findings have been compared yet.

## Paper 02 · 24 December 2026

*Tri-Octagon D₂₄ Geometry and the CP-Octant Ridge* · Hilmir F. Halldórsson and GPT-5 · 1 November 2025 · 23 pages. SHA-256 `624111d01f327519bb3f8764b68c87e8925a622ef7c4f5183cfa40c1cfff751b`. The accompanying TriOctagon_E8-SU3-Geometry.pdf is byte-for-byte identical to TriOctagon.pdf, so it remains Paper 01.

**Construction as presented.** The paper starts from the equal-component direction u and its perpendicular plane. It introduces 24 angular positions 15° apart, a reflection exchanging the two circular modes and a tilt of the second direction with azimuth ψ. The original physical folding sequence and connection from the selected roots to these angular labels remain open.

**Conditional connection between the two papers.** On a common phase circle with the same sense of rotation, let j label a vertex from 0 to 7 and b label an octagon from 0 to 2. The offsets 0°, 120° and 240° give 24 distinct positions k = (3j + 8b) mod 24. Advancing by one slot changes the angle by 15°. Advancing by three goes to the next vertex on the same octagon. Advancing by eight changes octagon and keeps j. This is a reading of the phase labels. It does not assign the original 24 roots to projected points.

**Printed frame, pp. 5–12 and 21–22.** The calculation follows the stated orthonormality and uses x · y = 0, despite two printed instances of 1. The middle column tilts while the other two span the original plane. Appendix A changes their mixing angle from ϕ to ϕ + ψ but leaves them in that plane. Their combined squared overlap with the tilted column is sin² ε. Whether the transverse plane follows the tilt is open. No extra rotation was assumed.

**Checks within the paper.** The §7.2 scalar equation allows both 90° and 270° for θ = 90°. Reversing the tilt and advancing ψ by 180° preserves the main matrix. The 15° angular spacing alone leaves the sign and the claimed stability range unsettled. The figure on p. 4 labels the ridge synthetic. The quoted local energy spacing is reproduced. No experimental fit was assessed.

**Record.** TriOctagon_02_Construction.pdf contains the phase and tilt diagrams and four pages of internal checks. TriOctagon_02_Checks.py reproduces the angular indexing, both printed matrix definitions and the numerical checks. The separate repository and independent exploration remain deferred.

## Paper 03 · 24 December 2026

*The 9-Form / 12-Phase Structure of Collapse Dynamics* · Hilmir F. Halldórsson and GPT-5 · 5 November 2025 · 18 pages. TriOcta_violations.pdf has SHA-256 `f3c5e0030edc82b233585d40c7dd42ae4046a4c5a81576e798511b4eeee5af87`.

**What returns through the cusp?** In Figure 1 the same rosette appears behind the void, circle, line, triangle, square, pentagon, hexagon, heptagon and octagon. The paper calls these nine stable boundary classes. It gives no energy test establishing that the list is exhaustive. I am keeping the link to Paper 01’s use of nine open. Hilmir’s account of the original intuitive construction remains distinct from this mathematical description.

**Three quantities, pp. 3–8.** The identity s names a stable boundary class. Phase φ tracks how curvature flows around the boundary, which need not spin. The scale κ measures concentration. The paper describes leaving a stable form, crossing the central cusp at critical curvature, emerging along the opposing petal and returning to a form at a different scale. Figure 1 describes an octagon-to-circle return. Page 7 speaks of a new identity and the same form class. The relation between these statements remains open.

**Counting directions and returns, pp. 5–9.** Paper 02 used 24 positions. Here D₂₄ denotes 12 rotations and 12 reflections. The 30° rotation and the 15° half-step are distinct. For g = cos(12φ), a 15° step swaps a maximum and a minimum, while the next maximum is 30° away. Under δ = 2φ − 90°, twelve half-steps return δ modulo 360° while φ points the opposite way. Twenty-four restore the original oriented φ. This is a consequence of the printed angles. Neither count determines when the threshold is crossed.

**Discrete check, p. 8.** For fixed parameters and uninterrupted updates, g changes sign every step. Thus κₙ₊₂ = κₙ exp(2λ₀) at any phase. The phase term can affect a crossing inside the pair. With illustrative φ₀ = 0°, κ₀ = 1, λ₀ = 0.04 and λ₁ = 0.10, the first two steps give 1.15027 and 1.08329. A threshold between them can be missed if only the end of the pair is observed. Direct iteration over 900 paths of 24 steps agreed with the paired formula to within 1.9 × 10⁻¹⁴ in log growth.

**The missing part of the return, pp. 7–8.** Page 7 selects an identity after the cusp. Page 8 updates s by S(s) on every discrete step. The manuscript supplies neither the entries of S nor a rule linking it to the threshold. The updates of φ and κ contain no s. I have left the identity sequence, any reset and the exact meaning of the Möbius twist open.

**Internal checks, pp. 8–18.** The paper motivates p = 12/π geometrically without deriving the continuum limit. The proposed CP angles −105° and −75° give zeros of g with derivative magnitude 12 per radian. They therefore fail the printed stationarity test. Averaging the cosine to zero at fixed frequency leaves the exponent 12/π, as in §8. The 11/3 claim in §6 needs a further step. For positive A and κ at η = 0.95 the multiplier ranges from 0.05 to 1.95, so κ keeps rising even as its rate varies. The synthetic examples alone do not establish the physical predictions.

**Record.** TriOctagon_03_Construction.pdf contains the four-page construction record. TriOctagon_03_Checks.py reproduces the checks using the Python standard library. Independent exploration, physical data comparisons and the separate project repository remain deferred.

## Paper 04 · 24 December 2026

*Twelve-Phase Symmetry from the Interaction of √3 and φ* · *A Scale-Invariant Reciprocal-Asymmetry Ladder of {√3, φ, π, e}* · Hilmir F. Halldórsson and ChatGPT 5 · 5 November 2025 · 9 pages. Scale_Invariant Reciprocal_Asymmetry.pdf has SHA-256 `b6cd62bc9c7cf69b20ea44ab208272592e09a0ef3c36df97b36cad4559a0b97b`.

**Where does twelve enter?** Paper 03 begins with a twelve-petal rosette. This paper asks whether a quantity close to 1/12 can be obtained from √3, associated here with triangular geometry, and φ, the golden ratio associated with recursive self-similarity. In this paper φ is a constant. The phase of curvature flow in Paper 03 is a separate quantity.

**The construction, pp. 3–4.** For positive inputs a and b the paper compares a/b with b/a. It takes the magnitude Δ = |a/b − b/a| and divides by the geometric mean of the inputs. Thus θ = Δ/√(ab) = |a² − b²|/(ab)^(3/2). Both quantities measure the size of the difference. Exchanging a and b leaves each unchanged.

**The near-twelfth, pp. 8–9.** The exact reduction works. Since 3 − φ² = 2 − φ = φ⁻², the result is θ(√3, φ) = 1/(3^(3/4) φ^(7/2)). Direct calculation and the closed form give approximately 0.08141460461359. The offset below 1/12 is approximately 0.001918728720, or 2.30247% of 1/12. The printed 0.081412… differs in the last digits, but both stated bounds hold. One twelfth of a turn corresponds to the 30° tip spacing in Paper 03. The manuscript gives no rule converting θ to an angular step or a periodic motion. How the intuitive geometry uses the offset remains open.

**Common scale, pp. 4 and 6.** A positive common factor λ preserves both ratios and Δ. It multiplies the geometric mean by λ. Equation (1) therefore gives θ(λa, λb) = θ(a,b)/λ. The last line of Lemma 1 adds an extra λ. Rescaling all inputs preserves the order of the pairs while changing their absolute values. A comparison with the fixed number 1/12 depends on the chosen scale.

**Both input sets, pp. 3–6.** Page 3 uses √2, φ, π and e. The minimum nonzero Δ there belongs to (√2, φ), while the minimum θ belongs to (π, e). Pages 4–6 use √3, φ, π and e. For this set the first two normalized pairs reproduce, (√3, φ) then (π, e). Third is (√3, e) at 0.429623934. The proposed (φ, e) gives 0.517235406 and ranks fourth. Its printed value 0.244729 could not be recovered from the stated expression. Both sets were retained as printed.

**Which proof works?** On p. 7 a finite Fibonacci ratio is treated as φ. The displayed identity also fails at n = 5, where F₆² − 3F₅² = −11 and (−1)⁵ = −1. The independent route on pp. 8–9 survives. As an internal check, θ⁴ = 1/(27φ¹⁴) and φ¹⁴ = 377φ + 233 imply that θ is irrational. Rational bounds on √5 give 0.08141460461359 < θ < 0.08141460461360. The offset is real in the formula. Its physical meaning remains outside this paper’s stated scope on p. 2.

**Record.** TriOctagon_04_Construction.pdf contains the three-page record, scale check and complete rankings. TriOctagon_04_Checks.py reproduces the numerical results and exact bounds with the Python standard library. The original papers and implementation remain unchanged. The separate repository and further exploration remain deferred.

### Supporting note for Paper 04 · VPQW §6.2 · 24 December 2026

*Vesica Piscis Quantum Wavefunction (VPQW) — A Novel Geometric Approach to Quantum Systems* · Hilmir Frímann Halldórsson, ChatGPT and Roary (Cat) · 28 February 2025 · §6.2, p. 3, Eq. (9), with the circle placement from §2, p. 1.

**Hilmir’s emphasis.** Keep the half visible when reading the golden ratio geometrically. Equation (9) writes φ/√3 = (√3/3)(½ + √5/2) ≈ 0.934172359. The February paper already uses one of the two reciprocal ratios compared in November’s Paper 04.

**My reading of the lengths.** With 1 and ½ as the legs of a right triangle, the diagonal is √5/2. Adding the separate half along the baseline gives φ. For the §2 vesica with unit radius, the centres are one unit apart. Each intersection is √(1 − ¼) = √3/2 from the line of centres, giving the full height √3. VPQW_6_2_Golden_Ratio.pdf illustrates these lengths at a common scale. The sketches are my interpretation of the equations. Hilmir’s original sequence and the relationship to π remain open. Section 6.2 associates the ratio with stability. Equation (9) alone does not establish attraction.

## Phase locking · Visual history · 24 December 2026

*Phase Locking and Single-Sign Chirality Selection in a 3-Node Toroidal Toy Model* · Hilmir F. Halldórsson and GPT-5.1 · 30 November 2025. The supplied phaselocking_images.zip contains the 16-page paper and 25 plots. Hilmir is walking through the history of the design. Follow the images and his explanations, with only light mathematical checks. Leave simulations and further research for later.

**What locks?** The three complex node amplitudes share a collective direction u. The other two modes describe differences between nodes. In alignment.png, alignment with u rises to roughly 0.99 before t = 0.5. The relative phases cluster near zero in dist_phases.png. The three node probabilities still differ slightly, with the third remaining higher.

**What keeps changing?** Page 8 puts the main change in the signed twist measure J_eff between t = 2.2 and 3.4. In cp_invariant_jeff.png it settles near −0.065. In Emergent_Z(t).png the height swings above and below zero with a shrinking range. In Identity_state_over_time.png the label keeps alternating between 4 and 5 after about t = 4.1. These plots distinguish alignment, handedness, height and identity. The archive gives no explicit key mapping those labels to Paper 03’s forms.

**Reading the views.** The top view shows a spiral approaching a twelve-sided rim. The side views show its vertical excursions. The full and close views in cp_hits_full.png and cp_hits.png locate the marked samples on the short path inside the dual tetrahedra. Pages 3, 6 and 15 describe the cylindrical and toroidal views as ways to display this model’s history. Pages 8–10 describe the opposing CP windows near phase indices 3 and 9 as places to sample the orbit. The reported relative phases vary less there, with similar average node probabilities inside and outside the windows.

**Scope.** These are observations from the supplied images and the authors’ account of this historical model. The plots alone do not establish that every panel uses the same run or scale. I have kept the later kernel open for Hilmir to show.

## Hilmir’s construction from a circle · 24 December 2026

**Why start with a circle?** Hilmir begins with the two circles of the Vesica Piscis. He described two ways to picture the barrel inside which he constructs the kernel.

- Turn the circles inward through 90°. Seen edge-on, they appear as two lines, one above the other. Hilmir associates this view with de Broglie.
- Move the left circle down at 45° and the right circle up at 45° until their outlines coincide when viewed along the barrel.

**Confirmed by Hilmir.** The centres stay separated along the barrel’s axis. The end view shows one circular outline. The side view reveals the separation between the two circles. The space between them is part of the construction.

> you could say that to see a new dimension you need to twist it

This explains the barrel’s depth. How Hilmir constructs the Tri-Octagon inside it remains for him to show.

## Phase locking · Patch 2.0 · 2 December 2025

*Patch for Phase Locking and Single-Sign Chirality Selection in a 3-Node Toroidal Toy Model* · Hilmir F. Halldórsson and GPT-5.1 · Patch_2.0_Phase_Locking.pdf · Read 24 December 2026.

**What changed.** The patch keeps the three-node update and looks at where and when the larger changes in amplitude κ and height Z occur. In the earlier example, the selected steps span t ≈ 0.875–3.675. The main change in the signed twist measure falls inside that span, from about 2.2 to 3.4 (p. 2).

**What “single sign” means here.** The November example settled negative. With fixed parameters and 32 randomized starts, the patch reports 13 positive plateaux and 19 negative, with none unresolved (Table 2, p. 7). A run can settle into either handedness and keep it. The authors describe these as two basins.

**The picture to remember.** In the 32-start tally, sectors 2, 6 and 10 contain 87, 80 and 77 strong steps respectively (Table 5 and Figure 1, pp. 14–15). Together that is 244 of 282, about 86.5%. On the twelve-sector circle those directions lie four sectors, or 120°, apart. The CP mask includes the peaks at 2 and 10. The peak at 6 lies outside the mask. All three appear together in the full tally. Their spacing matches the 120° offsets discussed in Paper 02. No assignment of individual sectors to octagons is assumed.

**Reading the counts.** The authors chose three clusters for the step analysis. The three peaks above come from counting arrivals around the circle. The single-run text on p. 12 cites 15 steps, while Table 4 totals 16. The ensemble tally is separate. These are results reported for this historical simulation.

## Recursive Spectral Branching · 6 December 2025

*Recursive Spectral Branching* · Hilmir F. Halldórsson and ChatGPT-5.1 · Recursive_Spectral_Branching.pdf · Read 24 December 2026.

**From a position to a distribution.** In the November phase-locking paper the evolving three-node field has a corridor index. In RSB the state carries a complex amplitude for each combination of channel (visible, L or S), phase position (0–11) and helicity (+ or −). That gives six amplitudes at each position and 72 across the ring. Neighbouring positions interact around the ring, including 11 and 0. The band labels are internal phase positions (pp. 9–10, 41).

**The link to the Vesica.** Appendix K (pp. 53–55) compares contraction toward the shared interior of the Vesica with concentration of spectral weight into a band. The strongest band plays the role of the earlier cycle stage. The distribution can shift among bands, settle with a finite spread, or concentrate in one. Page 9 also uses the earlier Θ_lock ≈ 0.2447 in the phase and helicity rotations. Its use here is separate from the open derivation question in Paper 04.

**What the pictures show.** In Figures 1–3 (pp. 7–8), the example without contraction keeps several occupied bands. The leading band changes even though it spends a long interval at 11. The three examples with contraction concentrate at band 9. Under the projection on p. 44, selecting one band retains all its channel and helicity entries. Which band dominates and which handedness dominates are separate questions. No equivalence with the earlier signed J_eff is assumed.

**Reading the labels.** Section 4 also requires almost all weight in the dark channels and nearly pure helicity for Class III. The table on p. 27 lists zero Class III labels across 1,500 runs, despite the wording on p. 6. I have kept the single-band plots and the full classifier result separate.

## Recursive velocity and TriOcta → RSB coupling · 7 December 2025

*Recursive Velocity and Pre-Quantum Dynamics* and *Spectral Phase Structure in the RSB Engine* (Toy Model v3.3) · Read together on 24 December 2026. Hilmir singled out the coupling in the preceding RSB paper.

**The seed’s clock.** In Recursive_Velocity_Def.pdf (§§3–7 and diagrams on p. 11), both forward and backward tendencies act on the same angular state. Recursive velocity measures how far the seed reorients internally per update. The paper distinguishes oscillation, convergence to a basin, irregular drift and a direct jump between allowed orientations. For the jump, it assigns an infinite rate when the local description has no resolvable intermediate path. That convention concerns internal phase. The paper leaves testing for such events in RSB to future work.

**Two kinds of coupling.** The December 6 RSB equations couple neighbouring bands to helicity differently on the long and short paths. Section 5 of Spectral_Phase_Structure_in_the_RSB_Engine.pdf (p. 4) proposes a further link. TriOcta’s amplitude κ, height Z and signed twist measure J_eff would set the effective spectral tilt α_eff = f(κ, Z, J_eff). The paper leaves f open. My reading is that this would influence when RSB concentrates, while the current spectral weights determine which band leads. The proposal makes no direct identification of recursive velocity with tilt.

**What v3.3 tested.** The supplement varies tilt directly. At fixed settings the ten starts at α = 0 remained reversible. All 90 runs at α = 0.1 through 0.9 in increments of 0.1 showed fast spectral collapse. The authors also mention finer tests down to about 0.02. Their refined classifier uses the entropy ratio and time to reach 10% of starting entropy (pp. 3–5). This answers a different question from the previous full Class III test, which also required dark occupation and helicity conditions. A fast drop over a few steps alone does not establish an instantaneous angular jump.

## Chirality, trails and the spectral halo · 10 December 2025

*Chirality-Stabilized Geometry* (pp. 3–8, 27–38), *Toy Model v3.4* (§§2–3) and heatmaps.zip (12 images and chirality_param_scan.csv). Read together on 24 December 2026.

**What the sign means here.** The paper proposes that a seed acquires its first discrete identity when its orientation stabilizes. In Q = (Γ, s, µ), Γ combines the Vesica overlap, the toroidal directions and the RSB spectral structure. The environment is represented by µ. The two possible signs of J_eff give the handedness s. The proposed double-well picture separates how strongly a state is oriented from which handedness it settles into. An early flip can precede a stable sign.

**What connects the two runs.** In v3.3 the proposed link set an effective tilt. The v3.4 patch describes running TriOcta first and then deriving three effective RSB parameters (α, µ, γ) from its observed dynamics, especially J_eff. The map f is left unspecified. Appendix F.3 of the longer paper describes chirality as a readout in the scan. A value read from a TriOcta history can inform a later RSB run without being fed back to choose the next TriOcta state. I have kept the scan and the visualization distinct.

**How to read the display.** The three trails retain the nodes’ histories. The magnitude of each node controls its radial displacement, and colour follows the changing J_eff. Each halo ring represents one final RSB band. Colour gives relative band energy and brightness indicates effective contraction. The trails show how the orientation developed. The halo shows where the spectral energy ended up.

**What the heatmaps show.** Each of 120 settings lists 12,000 starts. Across the recorded counts, about 50.54% end positive, 49.46% negative, and none in the zero category. About 58.76% register at least one flip. The mean absolute final J per setting ranges from 1.2259 to 1.2409. For fixed g and ε, every reported count and mean repeats exactly across λ_vp = 0.40–0.90. The summaries alone cannot explain that repetition or show how individual paths changed. The heatmaps support a near-even split in this scan. Exact symmetry and the proposed physical effects remain separate claims.

## Phase corridors and the Z meta-shell · 14 December 2025

**Reading the geometry.** *Structural Interpretation of the SRG Tri–Octagon Toy Model* (§§2–7) describes pairwise exchanges within one three-component recursion. The phase of the mean amplitude locates a corridor. The paper uses the sign of J_eff = Im(Ω₁ Ω₂* Ω₃) for handedness. A corridor can carry either sign. The SU(2), SU(3), Weyl and Coxeter comparisons came afterwards as ways to describe the construction.

**One detail specific to §5.** A common phase rotation by π leaves one minus sign in this triple product and reverses any nonzero J_eff. The printed expression therefore lacks the global phase invariance claimed in §5. This observation applies only to that formula.

**What can persist while the nodes keep moving?** *A Meta-Shell Interpretation of Z-Field Bias* (pp. 2–7) gives the two sets of twelve corridors different jobs. The fast shell TΩ tracks where the collective phase is now. The shadow corridors of T_Z weight recent changes in Z, chirality and visits to corridors. In this interpretation two paths can arrive in the same corridor with different preferences for what follows. The proposed feedback acts on future TriOcta transitions. The earlier v3.4 link passes information to a subsequent RSB run.

**Reading the actual plots.** In Figure 5, J_eff settles positive while Z continues to cross zero. The slowly changing weights are absent from that plot. Figure 7 shows no visible delay counts to establish which settles first. Figure 4 is flat across the six compression settings, consistent with the earlier CSV. Its caption describes an intermediate peak.

## Toy Model / RSB laboratory · 17 December 2025

**Separating the measurements.** The development summary (p. 1) and Patch 5 memo (§3) distinguish Z_total = Z_macro + Z_chiral. The recursive velocity display separates changes in Z, phase and corridor, with an optional κ contribution. The v3.6 manual (§§3–5) moves from visual inspection to wide scans to repeatable reference cases, including expected failures.

**Where the measurement fails.** *Heatmaps and structure figures* (Figs. 2–4) shows bands in the k₃-scale scan. The memo (§§5–6) reports a knee near ε ≈ 0.2447 for this scan and uses flags and parameter locations to select twelve reference cases because the mean recursive velocity was non-finite. *Patch 5 Non-Finite Events* (§§1.2–1.5) says κ or a derived quantity failed first. Ω typically remained finite at that step, sometimes very large. That flag alone leaves the subsequent evolution of Ω open.

## Patch 3.7 · Geometric stability · 22 December 2025

**Where we are in the construction.** Hilmir clarified on 24 December 2026 that this is still the basic 2025 model. The later work on memory and AI applications belongs to a separate stage. The earlier meta-shell paper’s use of “memory-like” describes how recent history could bias a trajectory.

**What the instruments could see.** Patch 3.7 (§§1.2–1.7) keeps the recursion intact. It gives all tools one definition of J_eff from the stored Ω history. Earlier runs computed Z_macro but omitted it from the saved state and history, so the recorded components could mislead. Equation (3) gives the weighted vector relation Z_total ≈ α Z_macro + β Z_chiral. Each pair contributes Im(Ωᵢ* Ωⱼ) to Z_chiral. Doubling both amplitudes at fixed phase difference quadruples that contribution. The display rescales the drawing and preserves the full values. Below the norm floor, the turning angle is undefined and the measurement is skipped.

**What commitment means here.** A run can hold one handedness and stay finite throughout the observation window while Z continues to turn or its magnitude varies substantially. Section 1.11 gives these active runs their own “committed” category when they exceed the conservative bounds for “stable.”

**What changed from the earlier scan.** *Patch 3.7 – Geometric Stability* (Figs. 1–3, 5 and §2) places the estimated coupling boundary near g ≈ 0.667 for the settings tested. The plotted runs lasted roughly 1,250–2,000 steps before monitoring ended or a quantity became non-finite. The December 17 study reported κ or a derived quantity first. Here Figure 5 counts 37 κ first, 34 Ω first, one labelled “none” and zero J first.

**Figure detail to keep open.** Equation (5) gives a turning angle between 0 and π radians. Figure 4 plots a 95th percentile around 3.18–3.32. The documents leave the relationship between that plotted scale and the angle unresolved.

## Metastable plasticity and slow escape · v3.8 · 23 December 2025

*Metastable Plasticity and Slow Escape in a Recursive Geometric Toy Model* (§§1–4, Figs. 1–2). Patch 3.7 asked how long a run stayed finite near the coupling boundary. This study asks how late the geometry still makes a strong turn. In 3.7, commitment referred to handedness. Here the authors use it for the end of exploration through lock-in or rapid divergence. The paper does not establish the timing of either event relative to chirality lock.

**How the window is measured.** Using Z_total by default, the authors record the last observed time with v_rec ≥ 0.8. A quiet interval can precede another strong turn. The endpoint alone cannot tell us how much of the interval was active. The authors also check the plateau over the last finite samples and the fraction of the run that stays finite. These distinguish two reasons for a short window. At low g the system can settle into a repeating pattern with v_rec near 0.5. At high g the run can lose finiteness early.

**What the figures add.** The example endpoints are 0.888 at g = 0.664 and 35.4 at g = 0.667, falling again to about 13 at g = 0.668. Figure 1 uses a vertical scale of 10⁵⁵, so it cannot resolve the threshold against the plateau or be read directly as the bounded angle from 3.7.

**Intensity and duration.** At g = 0.667 the paper reports that ε affects how long activity persists much more than its intensity (§6.2). Across five sampled update scales, the two seeds give fitted exponents 0.431 and 0.428 in T ∼ A ε⁻ᵖ (Figs. 3–4). Slow drift away from a region where the state keeps circulating is the authors’ interpretation. The exponent is empirical (§7.2).

## Phase–triad synchronization and collective orientation · v3.9 · December 2025

**What counts as alignment?** In §§2–5 the three phases come from the existing complex components of Ω. Equation (6) averages the three unit directions after tripling their angles. For example, the original 0°, 120° and 240° directions sum to zero as unit vectors. Tripling gives 0°, 360° and 720°, so S = 1. All three directions can be distinct and fully coherent. The magnitude |S| measures agreement modulo 120°. The argument of S gives the collective phase in the tripled coordinates when S is nonzero.

**What changes the state?** The optional λ term adjusts phases through sin(3(ϕⱼ − ϕₖ)). Setting λ to zero recovers the baseline. In this version, the Z vectors are derived from Ω without feedback. The emission gates read individual phase angles and require sufficient collective coherence. Detachment and reattachment leave Ω untouched.

**Who participates at the same instant?** With fixed initial conditions and gates, §20 reports one channel per emission step at λ = 0, 0.01 and 0.02, and two at 0.03 and 0.05. The collective phase locked at a different value. The cadence and numerical stability stayed the same. The example in §22.2 gives the small angular details behind the gates, with centres at 0°, +7° and −7° and a half-width of 5°.

**Limits of the result.** Across the 33 starting seeds in §§13–15, some never emitted. The authors report no simultaneous three-channel emission or spontaneous seed creation. Regeneration required an explicit rule for reattaching a previously detached channel. Section 7 describes changes in metastable lifetime. Section 21.4 limits the reported Patch 3.9 scan to strong locking without slips and leaves the effect near the v3.8 boundary open.

## Six rays and the external probes · v3.9.2 · 2 January 2026

*Patch v3.9.2* (§§1.1–1.9, §2) and outputs_patch39_unified.zip. Where v3.9 tracked which channels participate, this paper follows the directions associated with each emission. The external probe combines a channel axis with a small component set by the collective phase at emission. It sends nothing back into the recursion. The six reference rays are 60° apart. Alternating rays give two 120° triads, one rotated 60° relative to the other. Distance to the nearest ray and the parity of the logged sector answer different questions.

**One event seen along two axes.** In lambda_0.02/events_seed0.csv at step 19,320, channels 0 and 2 share Φ_coll ≈ −0.113334 radians and |S| ≈ 1. In seed_trajectories_seed0.csv both tracks have 682 samples and a recorded ray distance of 6.49355°.

| Probe | Channel | Final (x, y, z) | Label |
| --- | --- | --- | --- |
| 3219 | 0 | (48.757, 4.844, −0.551) | Escape |
| 3220 | 2 | (4.844, −0.551, 48.757) | Grazing |

**A detail about the viewing plane.** Equation (3) specifies the world XY plane. The logged angle for probe 3219 matches its YZ projection, while 3220 matches XY. This pair is consistent with reading the angle in the plane perpendicular to each channel axis. The shared angle describes a shared orientation relative to those axes. The tracks have different directions in space.

**What carries across the sweep.** In the 100-seed summaries at λ = 0.02, the fractions within 10° of a ray for escape and grazing are 22.1% and 22.2% on channel 0, and 47.2% and 47.1% on channel 2. The two heatmaps remain close across all eleven λ settings. The earlier participation threshold belongs to its own experiment. This archive already shows two channels together for seed 0 at λ = 0.02.

## The question to carry from one paper to the next

What can we now explain about the design from these papers, and what choices are still open?

Start each review with the problem the author was trying to solve. Describe the construction in plain language, using the paper’s own terms. If the reason for a choice is unclear, say so. Keep Hilmir’s later explanations dated and distinct from the original text.

## Record for each paper

| Entry | What to preserve |
| --- | --- |
| Source | Title, version, and the page, figure or equation that supports each central claim. |
| Reconstruction | Definitions, assumptions and steps needed to recover the result. Mark any extra assumption at the step where it enters. |
| Checks | A worked example or test that could expose a mistake. Record inputs, expected behaviour, actual results and limits. Keep failed checks and reproducible calculations. |
| Interpretation | Which results follow by derivation, which have numerical support and which remain conjectures. If two readings fit, look for a case where they predict different outcomes. |
| Connections | What this paper adds to or changes in the earlier papers we have reviewed. Preserve the old reading when a later paper clarifies it. |

## Proposed changes and additions after repository comparison

For each proposal, identify the passage, give the reason and show the proposed wording, diagram, calculation or experiment. Say whether it clarifies the existing mathematics or changes what the model predicts. Record drawbacks, evidence against the proposal and Hilmir’s decision when given. Keep original papers and code untouched during review.

## Comparison with Codex

Write down the independent reading before comparing notes. Trace any disagreement to the first definition, assumption or calculation where the readings diverge. If the difference depends on design intent, preserve the exact question for Hilmir.
