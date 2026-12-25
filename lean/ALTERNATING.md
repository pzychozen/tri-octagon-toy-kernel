# Alternating branch and common phase

See [the computed M2 host](M2JET.md), [local attraction](ATTRACTION.md), [terminal attraction](STRIP.md) and [the full Fourier trajectory](FLIGHT.md) for the additional hypotheses discharged since the conditional results below.

[Paper G, M2 and M3](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex#L196) · [Branch connection](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/main.tex#L78) · [Endpoint strip receipt](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/evidence/branch/submitted/data/ENDPOINT_STABILITY_STRIP.json)

Run `lake build TriOctagon.BranchChart TriOctagon.BranchPatches TriOctagon.Flip` from this directory. These three targets import the other four modules in this guide.

The selected model uses \(\epsilon=1/20\), \(g=1/5\) and the terminating well coefficients from the papers as exact rationals. `Alternating.paper` takes the real host \(u\), the larger compression eigenvalue \(m\), and \(\mu\) as arguments. It uses \(\lambda=(1+1/m)/9+\mu\). Host and eigenvalue enclosures remain separate proof obligations. Each theorem concerns a fixed map or a parameterized family of fixed maps.

## ABC-02 · Primitive lift

[BranchChart](TriOctagon/BranchChart.lean) implements the two columns of the paper's basis, the slice, its projection and the five-dimensional quotient. `orthogonal`, `read_slice` and `identify` give the orthonormality and uniqueness calculations for a positive first host component. `equivariant` proves that changing both imaginary signs commutes with the quotient. `exchange` starts with a positive, regular slice point, nonzero next gauge denominator, the equation \(\widehat Fz=Hz\), and a nonzero imaginary displacement.

[Alternating](TriOctagon/Alternating.lean) uses that exchange to prove `Exchanged.quotient_cycle`, `lift`, `other_regular` and `primitive`. In particular, a single native step takes the slice state to a unit multiple of its conjugate. In the second step the two unit factors cancel. `neutral` and `distinct` give the family under arbitrary common rotation. `reversal` proves sign reversal for all three oriented areas, both components of W and Γ, allowing zeros. This analytic corollary applies wherever a regular exchanged root is provided. The existence of those roots across the interval belongs to ABC-01.

## G-02 · Local onset

[Flip](TriOctagon/Flip.lean) proves the isolated imaginary crossing given \(0<m_2<m_1\). The scalar result `onset` uses an odd reduced map on a shrinking positive interval with signed counterpart. It has independent size and derivative remainder bounds. `small` proves that for sufficiently small positive \(\mu\), under these bounds with \(t=\sigma\mu\), \(B=K\mu^2\), and positive cubic coefficient \(c\), there is an exchanged attracting scalar cycle with

\[
 |a^2-\sigma\mu/c|\le K\mu^2/c,\qquad
 |\rho-(1-4\sigma\mu)|\le (8K+9\sigma^2)\mu^2.
\]

Here \(\rho\) is the cycle's two-step derivative. The host spectrum, slaved cubic jet, native center-manifold reduction, leading nonzero W and transverse attraction still need independent verification. No numerical upper extent for the onset regime is inferred.

## ABC-01 · Joining patches

[BranchPatches](TriOctagon/BranchPatches.lean) handles the normalized root problem abstractly. A patch supplies a complete nonempty metric box, contraction into itself, continuous dependence at fixed states, a continuous chart, and equivalence of fixed points to zeros in that chart. `Patch.continuous` derives parameter continuity by bounding root displacement by the parameter residual divided by one minus the contraction factor. `Connector.equal` requires a common separating distance and a contraction inequality between the two regions, without a self-map on the connector. `adjacent`, `glue` and `connection` join the exact 128 intervals \([i/25600,(i+1)/25600]\) via 127 such tests, identifying supplied endpoint zeros. The actual normalized removable equation, its patch and connector enclosures, smoothness and identification with M2 and M3 remain inputs to this continuation argument.

## ABC-03 · Endpoint strip

[Strip](TriOctagon/Strip.lean) starts from the 25 intervals in the receipt's `stability.D_Fhat`, expressed with denominator \(2^{240}\), and the prescribed Q and approximate inverse R with denominator \(10^{19}\). `checked` evaluates exact integer interval products and row sums by kernel reduction. `defect` and `transformed` relate the calculations to real matrices. They bound the inverse defect by \(10^{-12}\) and the infinity norm of \(R(HD)^2Q\) by 0.96004.

[StripLimit](TriOctagon/StripLimit.lean) proves Q bijective, and `similarity` bounds the transformed two-step operator norm by 0.96005, strictly below 0.9601. `twice` derives the two-step derivative using the exchange equation and symmetry. `local_attraction` and `BranchChart.shape_limit` prove convergence under repeated quotient pairs in a neighborhood of the exchanged point. The remaining certificate obligation is to establish the input derivative enclosure for the selected root throughout \(4999/10^6\le\mu\le1/200\). No stability inference is made for the rest of the connected interval.

## G-03 · Capture after entry

[AlternatingLimit](TriOctagon/AlternatingLimit.lean) proves real differentiability of the native step where its prestage entries are nonzero, including across argument cuts. `constant_phase` derives summability of the changes of unit phase from summable slice errors and differentiability at the cycle. The two native subsequences thus converge to one common rotation. `Trap.advance`, `Trap.limit` and `Trap.at_entry` propagate membership and obtain the required summability from the contraction estimate. `repaired` specializes to the exact Fourier input of squared norm three, the parameter offset 1/200, rate 4789/5000 and index 301. `reflected` transports limits to the conjugate entrance.

This argument assumes the regular exchanged point, trap estimates and direct membership at the indicated index. It does not replay the 301 enclosures or the trap and symmetry certificates, or prove first entry. It makes no use of a proposed second trapping box.
