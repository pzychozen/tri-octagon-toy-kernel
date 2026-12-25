# 002 · Tri-Octagon D24 Geometry and the CP-Octant Ridge

Hilmir F. Halldórsson and GPT-5 · 1 November 2025 · 23 pages · Read 24 December 2026

[Paper 002](TriOctagon_D24-CP-Octant-Ridge.pdf) · [Paper 001](../001_TriOctagon/TriOctagon.pdf) · [Illustrated notes](output/pdf/002_D24_construction.pdf) · [Checks](verify.py) · [Results](results.json) · [Notebook](../START_HERE.md)

## 1 | From a fixed axis to a tilted direction

**What changed.** Paper 001, page 20, fixes the second column of the neutrino mixing matrix on the equal-flavor axis u. Paper 002 keeps u as the reference. It gives the second column a tilt ε away from u and an azimuth ψ that says which way it leans. The axis, the direction being tilted and the plane in which phase is measured now have distinct roles.

**The paper’s aim.** Pages 1-4 ask whether a preferred phase near −90° and an atmospheric angle above 45° can persist together over a finite range. The authors call that correlation the CP–octant ridge. Here “octant” refers to which side of 45° the atmospheric angle occupies. The proposed half-width is 15°. Figure 2 is labeled synthetic.

### The common frame

Section 2 takes u = (1,1,1)/√3 and two perpendicular unit vectors x and y in the plane perpendicular to u. The checks use the orientation given on page 20 of paper 001. Its circular basis appears on page 24 of that paper.

> x = (1,−1,0)/√2        y = (1,1,−2)/√6        e± = (x ± i y)/√2

Complex conjugation exchanges e₊ and e₋. The authors use this exchange to represent CP. Section 2 also restricts positions around the transverse circle to 15° increments. This is the working geometric premise here. The paper starts directly from the flavor frame, without using the E₈ projection calculation to place these points.

[Figure 1. The paper’s phase circle and the separate tilt of column two.](output/pdf/002_D24_construction.pdf#page=1)

**Reading convention.** Pages 5 and 21 print x · y = 1 alongside “orthonormal.” Unit vectors with dot product one coincide. The computations use x · y = 0 as specified by the orthonormal frame on page 3. For complex columns the inner product is a†b. This assumption is explicit in the test record.

## 2 | Which plane moves with the tilt?

**Equations (3)-(5), page 7.** Write t = cos ψ x + sin ψ y. The paper rotates two complex modes within the original transverse plane and gives column two a component in that plane. Here a denotes the internal mixing angle ϕ and q = exp(−iϑ) carries the relative phase.

> ν₁ = cos a e₊ + sin a q e₋
> ν₂ = cos ε u + sin ε t
> ν₃ = −sin a e₊ + cos a q e₋

### A direct check of the three columns

The first and third columns are perpendicular unit vectors spanning the complex plane perpendicular to u. The second column also has unit length. Its projection onto that plane is sin ε t. Resolving that projection along the other two columns gives an exact test.

> |ν₁†ν₂|² + |ν₃†ν₂|² = sin² ε

At zero tilt the right side vanishes. With a small nonzero tilt it is positive, so at least one of the two overlaps is nonzero. This happens even though each column separately has length one. The printed matrix U therefore fails U†U = I in the proposed nonzero tilt regime.

### Appendix A gives a second version

Pages 21-22 first rotate the transverse pair by ψ to obtain h₊ and h₋, then by ϕ. Expanding those columns gives the same expressions above with a = ϕ + ψ. The main text uses a = ϕ. The extra rotation changes the directions within the plane. Both versions keep the same plane and give the same overlap sum.

| Tilt ε | Section 4 overlap sum | Appendix A overlap sum |
| --- | --- | --- |
| 0 rad | 0 to precision | 0 to precision |
| +0.10 rad | 0.0099667111 | 0.0099667111 |
| −0.10 rad | 0.0099667111 | 0.0099667111 |

The numerical illustration uses ψ = 30°, ϕ = 15° and ϑ = 90°. These are check inputs. The identity holds for arbitrary choices of those angles.

**Open point.** Appendix A describes a plane perpendicular to ν₂. Its displayed vectors remain perpendicular to u. Whether the original construction moves the plane with ν₂ remains unresolved here.

## 3 | What the 15° steps establish

**Sections 2 and 7.** Figure 1 puts 24 directions on a circle. Number them k = 0 through 23. One step r takes k to k + 1, and the reflection f takes k to −k, with indices read modulo 24. The identities r²⁴ = f² = 1 and frf = r⁻¹ hold. There are 24 rotations and 24 reflected actions. Page 13 calls the full group order 24, which counts only the rotations in this convention.

### Three statements about fixed phase

Page 10 describes an operation on the angle, while page 13 gives an equality between complex phases. The checks keep these separate. The table uses a 90° rotation and lists angles modulo 360°.

| Printed step | Condition being checked | Solutions |
| --- | --- | --- |
| §5.4, angle map | ϑ = −(ϑ + 90°) | 135°, 315° |
| §7.2, exponentials | 2ϑ = 2θ, θ = 90° | 90°, 270° |
| §7.2, following line | 2ϑ = 180° − 2θ | 0°, 180° |

For the second row, equate the arguments in exp(−iϑ) = exp(iϑ) exp(−2iθ) modulo a full turn. The next printed line changes that congruence. The exponential equality admits both signs of 90°. None of these calculations selects a unique sign and a range of stable departures.

### The phase convention matters

The operation on coefficients also matters. A linear swap of e₊ and e₋ reverses the rotation under conjugation by the swap. Full complex conjugation on page 5 exchanges the basis vectors and conjugates the phase factors too. Applied before and after R(θ), it gives R(θ) again. The two operations agree on the bare pair but act differently on a general complex combination.

In the rotation law on page 5, the two circular vectors acquire phases of opposite signs. Under that law, taking the tensor square as in paper 001, equation (9), doubles the phase. A 90° rotation then gives a 180° tensor phase. Page 3 of paper 002 refers to a 90° spin-2 phase. The link between that usage and the phase in the mixing columns remains unspecified.

**What follows from the grid.** The three step sizes on page 14 are 15°, 30° and 45°. All reach 90° exactly. The first places neighboring nodes at 75° and 105°. Selecting which nodes persist, translating ϑ to the observable phase and excluding coarser grids require information beyond that count. The synthetic contours on page 4 do not supply the scan inputs or the criterion for retaining a point.

## 4 | What the observable checks show

### Tilt sign and the two angular formulas

**Pages 7-9.** The paper associates positive tilt with inverted mass ordering and negative tilt with normal ordering. Replacing (ε, ψ) by (−ε, ψ + π) reverses both sin ε and t, leaving ν₂ unchanged. Section 4 then leaves the entire matrix unchanged. Appendix A changes the overall signs of columns one and three. The displayed probabilities cannot distinguish those signs. No mass eigenvalues enter the construction shown.

**Pages 7 and 22.** At ε = ψ = ϕ = 0 and ϑ = 90°, both versions are unitary and have ν₁ = e₊, ν₂ = u and ν₃ = −i e₋. With the stated x,y frame, |Uₑ₃|² = (xₑ² + yₑ²)/2 = 1/3. The page 7 leading expression gives zero. In the quartet on page 22, the two middle-column factors give 1/3 and the remaining product has imaginary part −1/(2√3). Thus J = −1/(6√3), while the printed sine product vanishes. These are checks of the formulas at zero tilt, outside the claimed positive-tilt ridge.

### The row correction and the energy scale

**Pages 11-12.** Equations (6)-(9) give a unitary rotation of the electron and muon rows. Its first-order signs check and the third row is unchanged exactly. Left multiplication preserves U†U, including the overlaps on review page 2. At zero tilt with the page 2 check angles and zero charged phase, equation (9) gives a derivative of −1/3 per radian for |Uμ₃|² at α = 0. A first-order change is possible.

**Pages 14-17.** Inserting L = 1300 km, Δm² = 0.00244 eV² and E = 2.5 GeV into equation (11) gives a local spacing magnitude of 0.4062 GeV. The phase falls as E increases, so the positive phase step in (10) goes toward lower energy. Equation (12) gives 0.4529 GeV with its printed substitution and sin²θ₁₃ = 0.022. The lines in figures 3-5 mark phase intervals. The curves do not have an extremum at every marker.

**Scope.** Sections 8-10 report predictions for mass ordering, the upper octant and a CP asymmetry. I could not reproduce the ridge, its width or the quoted peak |ΔP| of 0.12 ± 0.02 from the supplied formulas. No experimental data, later project work or alternate construction entered these checks.

### Replay

In Command Prompt from 002_D24, run conda activate torment and then python -B verify.py. The script checks both source hashes and writes results.json. Python 3.11.15 and NumPy 2.4.4 were used with double precision, absolute tolerance 10⁻¹², exact integer node checks and no random sampling.
