# Paper 001 | Tri-Octagon Geometry and SU(3) × SU(2) Symmetry Closure

Hilmir F. Halldórsson and GPT-5, 29 October 2025 · [Original PDF](TriOctagon.pdf) · [Illustrated review](output/pdf/001_TriOctagon_review.pdf) · [Checks](verify.py) · [Results](results.json) · [Proposals](../PROPOSALS.md)

## 01 | What survives a full turn?

**Reading the design.** The opening pages ask how three circulating parts can share a center, preserve their individual orientations and leave the whole balanced. Page 4 describes an independently motivated folded octagon. Page 14 describes the triangular opening as a shared constraint and explicitly leaves mechanical energy transfer open. These are statements in the jointly authored paper. I cannot assign every interpretation in it to Hilmir personally.

### Two views of the same balance

In the three label coordinates on pages 2 and 20, let P send the first basis vector to the second, the second to the third, and the third back to the first. Let u = (1,1,1)/√3. The component retained by averaging one full cycle is exactly the projection onto u.

> (v + Pv + P²v)/3 = (u · v)u

Each coordinate on the left gets the sum of all three entries once, divided by three. For v = (1,0,0), the three vectors sum to (1,1,1). Subtract (1,1,1)/3 from each and the three remainders sum to zero. They have equal squared length 2/3 and mutual dot product −1/3, giving 120°.

[Figure 1. Looking along the common axis shows cancellation. Looking from the side shows the part that remains.](output/pdf/001_TriOctagon_review.pdf#page=1)

**The condition matters.** The three contributions here are matched copies under one cycle. Arbitrary choices of one point on each of three circles need not cancel. The label axis needs an explicit placement before it becomes a line in a spatial model.

### What I would carry forward

The paper gives a precise question about which distinctions survive a change of view. Its 24 roots do contain a three-way symmetry. The claimed Coxeter projection fails a separate test. I keep the folded geometry open and give a different, explicitly labeled construction on review pages 3 and 4. This paper supplies no NGI state update, training rule or memory mechanism.

## 02 | Testing the printed projection

**Source.** Pages 4-6, equations (1)-(6), and the code appendix on page 40. I transcribed the displayed rows and multiplication order. The first test asks whether the specified eigenplane exists, before plotting anything.

### A failure before the projection

All 24 entries in the three octets are distinct roots of squared length 2. The seventh row in the separate reflection list has seven minus signs and one plus, all scaled by 1/2. Equation (2) requires even parity. Its dot product with row eight is −3/2. With the displayed reflections, the exact characteristic polynomial is

> p(t) = t⁸ − (t⁷ + t⁶ + t⁵ + t⁴ + t³ + t² + t)/4 + 1.

Its greatest common divisor with the 30th cyclotomic polynomial is 1. The required 12° eigenvalue is absent. The product fails C³⁰ = I and maps only 56 of the 240 roots back into the set. Reversing the order gives the inverse with the same obstruction. A nearest eigenangle of 8.234° would change the problem.

### A separate control with a valid E₈ basis

I retained the six consecutive differences and used e₆ + e₇ and −(e₁ + … + e₈)/2 for rows seven and eight. The Gram matrix has the E₈ diagram with arm lengths 1, 2 and 4. Every reflection preserves the enumerated roots. The product has characteristic polynomial Φ₃₀ and order 30.

[Figure 2. In the control plane the highlighted roots occupy all eight rings. The three octets have different angular spacings.](output/pdf/001_TriOctagon_review.pdf#page=2)

With that basis in the appendix order, the full set gives eight rings of 30 points. From inside out, the selected counts are 2, 2, 2, 2, 2, 6, 6, 2. No selected root returns to the selection under C¹⁰. For this fixed basis, all 40,320 orders give 128 distinct products. The selection occupies six rings for 10,080 orders, seven for 26,880 and eight for 3,360. These ring counts are numerical. The next argument is exact.

## 03 | Eight triangles in the root list

### Why one ring cannot keep the 24 points distinct

Take any linear map L into a plane. In the first block the pairs 12 and 34, 13 and 24, 14 and 23 all have the same image midpoint m = L(e₁ + e₂ + e₃ + e₄)/2. Here 12 abbreviates e₁ + e₂. Suppose all the images lie on one circle. The opposite pairs force its center to be the origin if the images are distinct.

Write each chord as m ± d. Equal radii require m · d = 0 and fix the length of d. For nonzero m this specifies just one unordered chord in a plane. The three chords coincide. For m = 0 each pair already contains opposites, duplicating the listed negative images. Either way the 24 images cannot be distinct. This rules out exact equality. The paper gives no tolerance for an approximate version.

### Which operation actually cycles the list?

For a genuine C with the exponents on page 4, C¹⁰ has order three and no fixed direction. Thus I + C¹⁰ + C²⁰ = 0. Every selected root has coordinate sum +2 or −2. Three such sums cannot add to zero, so the list contains no complete C¹⁰ orbit. An order-three action cannot have a single orbit of 24 points, and an order-30 rotation cannot have an eight-cycle.

**Reviewer construction.** Instead, send basis labels through D = (2 3 4)(6 7 8), fixing 1 and 5. Coordinate permutation preserves the root set. Applied to equations (4)-(6), it cycles the three octets exactly. Each row below gives one orbit and its overall negative gives a second.

| Start in A | After D in B | After D² in C | Return to A |
| --- | --- | --- | --- |
| 12 | 13 | 14 | 12 |
| 34 | 24 | 23 | 34 |
| 56 | 57 | 58 | 56 |
| 78 | 68 | 67 | 78 |

Every row has squared norms 2 and pairwise dot products 1. Each side has length √2. After subtracting the row centroid the dot products are exactly those on review page 1. Before centering, each row sum has squared length 12. D fixes a four-dimensional subspace, so identifying it with C¹⁰ would lose this distinction. The choice of D is mine.

### What works for one octet at a time

Each octet’s four positive vectors r₀ to r₃ have disjoint supports, squared length two and mutually zero dot products. In printed order choose the two columns of Q by summing rⱼ cos(jπ/4)/2 and rⱼ sin(jπ/4)/2 respectively, for j = 0 through 3. They are orthonormal. The positive pairs project to successive unit directions 0°, 45°, 90°, 135°. Their negatives complete a regular octagon.

The three planes obtained this way are distinct. Transporting the frame with D preserves the local vertex coordinates. A 120° offset between drawings would be an extra choice. The first circular mean in §3.4 also needs a replacement, since antipodal pairs cancel exactly. Use a labeled first vertex to preserve orientation.

## 04 | The tetrahedron inside each block

**Reviewer construction from equations (4)-(6).** The six positive pairs on labels 1 through 4 can be read as the six edge midpoints of a regular tetrahedron with vertices 2eᵢ. Each octet supplies a pair of opposite edges. This explains the particular groupings on page 5 without first imposing a planar octagon.

Let b = (e₁ + e₂ + e₃ + e₄)/2. Center the tetrahedron by subtracting b. The vectors d₁ = 12 − b, d₂ = 13 − b and d₃ = 14 − b are orthonormal. The other three centered midpoints are their negatives. In this frame the four vertices are

> (1,1,1),   (1,−1,−1),   (−1,1,−1),   (−1,−1,1).

Negating gives the opposite tetrahedron after separately centering the negative block. Both share the same six edge midpoints. A midpoint alone cannot identify its parent tetrahedron. D fixes the first vertex and cycles the other three. The fixed vertex direction is exactly u in this frame. The second block on labels 5 through 8 repeats the construction in a different subspace.

[Figure 3. Opposite edges share a color. The tetrahedron, its opposite and the balanced vertex are reconstructed in one centered block.](output/pdf/001_TriOctagon_review.pdf#page=4)

### A test against the weights on page 26

Choose the same ordering in both blocks. For an input r take its three dot products against each block’s d vectors, add the two triples and divide by √2. Resolve this result on x, y and u from page 20. These are three orthonormal measurement directions in eight dimensions. The transverse coordinates of 12, 13 and 14 are exactly

> (1/2, 1/√12),   (−1/2, 1/√12),   (0, −1/√3).

These are equation (12). The signed coordinate along u takes values ±1/√6, twelve of each. But the 24 labels give just six distinct triples. Turning the second transverse frame by 45° gives twelve distinct planar points instead. Aligning the blocks is a choice. Neither construction yields the claimed 24 distinct planar vertices or determines the physical fold.

## 05 | What a mirror changes

### Recovering direction from a length

Pages 6-15 describe the opening, a fold and opposing circulation. In §8.1 the height is the length of the component outside the projection plane. It is even in r and nonnegative. In particular, opposite roots give the same height. A signed measurement against a chosen unit normal is odd and generally has smaller magnitude.

> h(r) = √(2 − ‖π(r)‖²) = h(−r)        z(r) = r · n = −z(−r)

The complement of a plane in eight dimensions has six dimensions. A length alone cannot select one direction there. Three lifted vertices still give at most a triangle. A tetrahedron also needs a fourth vertex outside its plane. The edge construction on review page 4 supplies four vertices by an additional rule. It does not derive the fold in §8.

### Which symmetry has been established?

The three weights in §10.1 telescope to zero. They are weights of the three-dimensional representation built from two fundamental weights. The cyclic permutation is one subgroup of the six permutations of three labels. For a transposition J and a cycle P, direct calculation gives JPJ = P⁻¹. These operations generate S₃. They do not commute as the direct product in §§15-18 would require.

The direct sum in §7.3 has zero intersection between its two indicated factors. It supplies no common nonzero Cartan generator. An actual action of E₆ on these labeled points and a specified SU(2) embedding are still needed. In §11.1 the displayed σ_z applied to (1,−1) gives (1,1). It does not exchange the two basis states.

### A verified swap, with its convention

At fixed u, reflection y → −y exchanges e₊ and e₋ and therefore their tensor squares in equations (8)-(11). Both tensors are transverse, symmetric and traceless. Acting on both factors with the summed rotation generator gives eigenvalues ±2. Full inversion sends each e to −e and leaves its square unchanged at fixed axes. A rotation by π about x also reverses u. These maps require separate treatment if momentum changes.

Pages 38-39 give squared tensor norm 2 where the printed unit vectors give 1. Scaling the tensors by √2 gives 2. Equation (49) needs the spatial dot product and spatial momentum norm. The four-dimensional contraction of W with the four-momentum vanishes by antisymmetry. This check covers the polarization algebra, leaving the physical identification of the tetrahedra open.

## 06 | What the mixing matrix fixes

**Pages 20-23.** The paper explicitly imposes u as column two. The other columns use x and y, so their complex orthogonality follows from the real orthonormal frame and a unit-modulus phase. Denote the phase in those columns by d to keep it separate from the observable phase δ_CP in the standard mixing convention.

### Results that follow from the columns

> |Uₑ₃|² = sin²φ/2 + cos²φ/6 − sin(2φ) cos(d)/√12
> sin²θ₁₂ = 1 / [3(1 − |Uₑ₃|²)]

The solar relation gives 0.34090134 at the supplied reactor input 0.0222. On a grid of 4,453 pairs, the unitarity, reactor and solar identities and the signed J formula below have maximum absolute error below 7 × 10⁻¹⁶.

### Two choices with the same reactor input

At d = 0 the reactor expression becomes (2/3) sin²(φ − 30°). The two values below both retain the same middle column and the same reactor input. The atmospheric angle comes directly from sin²θ₂₃ = |Uμ₃|² / (1 − |Uₑ₃|²).

| φ | d | sin²θ₁₃ | θ₂₃ | J |
| --- | --- | --- | --- | --- |
| 19.485586° | 0° | 0.0222 | 38.883764° | 0 |
| 40.514414° | 0° | 0.0222 | 51.116236° | 0 |

So the fixed column alone leaves both sides of 45° available. Section 13 would need an additional operation on the matrix that selects its proposed 45° and phase sign. No measurement comparison is needed to see this freedom.

### Three corrections to the formulas

**Special limit.** At φ = 0 the printed third column gives |Uₑ₃|² = 1/6. The choice φ = 30°, d = 0 gives zero and the tribimaximal moduli.

**Sign.** In the product printed in §12.2, Uμ₂ and Uₑ₂ each equal 1/√3. Expanding the remaining two factors gives J = −sin(2φ) sin(d)/(6√3). The largest absolute value needs both sine magnitudes to be one. Conjugating the matrix reverses J while leaving all moduli fixed.

**Atmospheric relation.** Equating the squared moduli of the standard μ2 and τ2 entries gives (c₁₂² − s₁₂²s₁₃²) cos(2θ₂₃) = 2c₁₂s₁₂s₁₃ cos(δ_CP) sin(2θ₂₃), using c and s for cosine and sine. The tangent equation on page 20 does not follow. See [PDG 2024, equation 14.33](https://pdg.lbl.gov/2024/reviews/rpp2024-rev-neutrino-mixing.pdf#page=7).

## 07 | Testing a three-cycle on particles

### Color neutrality needs the full action

Pages 26-28 give the invariant meson trace and antisymmetric baryon tensor. The first is invariant under conjugation, the second under determinant-one transformations. Both pass the cycle and center tests. The converse can be tested inside the paper’s own matrix space.

Take M = P, the forward three-cycle matrix. It is traceless, commutes with P and is unchanged by any scalar center under conjugation. Yet U = diag(i,−i,1) has determinant one and U M U† differs from M. Thus a traceless octet member passes the proposed two tests. A test of these symmetries alone cannot establish a color singlet or a mechanism for confinement.

### Follow both indices

I use the arrows in equation (13) for column vectors. The displayed matrix there runs backward. To discuss the named mesons on page 29, label the three slots by flavors u,d,s and cycle both the quark and antiquark labels. The color singlet remains separate. This is the distinction the paper itself makes for baryons on page 30. See [PDG 2024, Quark Model, §§15.2-15.3](https://pdg.lbl.gov/2024/reviews/rpp2024-rev-quark-model.pdf#page=3).

> π⁺ → K⁰ → K⁻ → π⁺          π⁻ → anti-K⁰ → K⁺ → π⁻

A permutation of order three cannot swap just two pions. In the neutral sector the two traceless diagonal combinations are independent and orthogonal to the equal diagonal. Sharing a zero weight does not place them on the singlet line.

### The decuplet and the two octets

Cycling the constituents of the ten symmetric triples on page 30 gives the orbits below. Their row order within a triple is immaterial. The line after equation (30) correctly moves sss. Equation (30) itself fixes it.

| Orbit | First | Second | Third |
| --- | --- | --- | --- |
| Outer corners | uuu | ddd | sss |
| Mixed counts | uud | dds | uss |
| Mixed counts | uus | udd | dss |
| Fixed | uds | uds | uds |

For the octet, uud → dds → uss and udd → dss → uus visit the Σ and Ξ tiers in opposite orders. In §18.3 removing the symmetric and antisymmetric parts leaves rank 27 − 10 − 1 = 16. Both octets remain. Selecting one octet or the symmetric spin-flavor combination requires a further choice of coupling.

## 08 | What I would keep for paper 002

### A cancellation with a specific premise

The octet mass calculation in §§18.5 and 19 works under equation (33). In order N, Λ, Σ, Ξ the coefficient columns for M₀, α and β are (1,1,1,1), (1,0,0,−1) and (1/2,0,2,1/2). They have rank three. Their unique left null vector up to scale is (2,−3,−1,2). It cancels the common mass too.

> 2M_N + 2M_Ξ − 3M_Λ − M_Σ = 0

Using just the four inputs printed on page 37, the two averages are 1128.602 and 1135.05075 MeV. The difference is −6.44875 MeV, or 0.57139% relative to the first. An extra γY² changes the unaveraged combination by 4γ. The cancellation depends on the operator chosen. The geometric argument would need to explain that choice.

### Closure, stability and what “nine” means

Page 8 first uses nine to mark completion of a cycle. Sections 6.2 and 10.4 then count a radius as another degree of freedom. A radius calculated from the projected point carries no independent coordinate. The cycle and the common constraint in §9 leave the evolution law open.

As a logical test, compare v → Pv with v → 2Pv on vectors whose coordinates sum to zero. Both preserve this zero sum. One keeps the norm fixed and the other doubles it at each step. Only the first returns the whole state after three steps. These examples test the inference from balance to stability. They are reviewer examples, with no proposed change to NGI.

### The question to carry forward

**When the two tetrahedra share the same midpoint positions, what in the original construction tells you which orientation you are looking at?** A signed label, a direction of travel and a spatial placement carry different information. I will leave this open for the author or a later paper. The construction on review page 4 is only one way to make that distinction visible.

### Reproducing the checks

From this review’s folder in Command Prompt, run conda activate torment and then python -B verify.py. The script verifies the source hash and writes results.json. Python 3.11.15, NumPy 2.4.4 and SymPy 1.14.0 were used. The reflection and coordinate identities use exact arithmetic. Numerical plane and mixing checks use double precision with absolute tolerance 10⁻¹⁰. The angle grid covers φ = 0° to 180° by 3° and d = −180° to 180° by 5°. No random samples, later kernels or fits were used.
