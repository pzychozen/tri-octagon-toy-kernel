# What the historical comparisons distinguish

## Repeated time in the observer

[HISTORY §§5–5.1](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/KERNEL_HISTORY_AND_COMPARISON/source/KERNEL_HISTORY_AND_COMPARISON_v0.1.md) specifies a clock advanced by adding the binary64 literal 0.1 after each update. Multiplying the update count by that literal can change the result.

[ObserverClock](TriOctagon/ObserverClock.lean) represents each time as an integer multiple of 2⁻⁵⁹. For both expressions, Lean checks all 1,024 positive updates. Each exact pre-rounding operand lies in the declared binade. The rounded integer is on its grid with at most half a spacing of error, and ties select even. Literal conversions receive separate checks.

| Comparison | Updates |
|---|---:|
| Repeated addition gives an earlier time | 422 |
| Both agree | 15 |
| Repeated addition gives a later time | 587 |

The first split is at update 6. At update 8 the repeated value is `0x1.9999999999999p-1` and the product is `0x1.999999999999ap-1`. The [HistoryRows](HISTORY_ROWS.md) terminal comparison uses the repeated clock with an arbitrary profile, starting triad and observer mode. The native kernel never reads the clock.

The difference between 1 minus rounded 0.99 and the rounded 0.01 innovation is exactly **5 × 2⁻⁵⁹**. This check concerns the literals and the specific positive clock arithmetic. Binary64 phase evaluation, underflow, exceptions and historical runtime identities remain outside the proof.

## What a complete correlation history loses

[HistoryChart](TriOctagon/HistoryChart.lean) checks the ordered basis in [HISTORY §8, equation (15)](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/KERNEL_HISTORY_AND_COMPARISON/source/KERNEL_HISTORY_AND_COMPARISON_v0.1.md#L244). The zero state has zero chart. Positive total power fixes the first coordinate at \(1/\sqrt3\). Two such charts agree exactly when the channel powers are proportional. The stored total power removes the scale ambiguity.

There is a stronger obstruction to recovering the EMA in [equation (9)](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/KERNEL_HISTORY_AND_COMPARISON/source/KERNEL_HISTORY_AND_COMPARISON_v0.1.md#L136). Choose any of the three historical profiles and the **same** positive amplitudes \(r_j\in[1/2,3]\). Start two triads at \(+ir\) and \(-ir\), with both memories zero. These are constructed initial conditions.

1. [HistoryRay](TriOctagon/HistoryRay.lean) shows that the entire amplitude box maps into itself. The same real amplitudes evolve in both runs and the common phase stays fixed. In particular no prestage component hits zero.
2. At every update the two Hermitian matrices \(\Omega_i\overline{\Omega_j}\) coincide. Every channel power, chart coordinate and signed area agrees. All signed areas happen to be zero in this example.
3. The cubic \(J\) in the positive run is the product of the amplitudes and is at least \(1/8\). The other run has the opposite cubic. Thus the positive innovation is at least \(1/9\), giving
\[
m_n^-=-m_n^+,\qquad m_n^+\geq \frac{1-(99/100)^n}{9}.
\]

[HistoryContrast.no_decoder](TriOctagon/HistoryContrast.lean) proves that even the entire infinite sequence of those matrices cannot determine the memory at any fixed positive update for all inputs. The absolute phase is missing. This concerns the historical observer in exact arithmetic and makes no claim about memory quality or the provenance of the recorded trials.

## What a zero axial discrepancy can hide

[The AX02 observer](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/axial_observables.py#L220) exposes a predicted area matrix, a supplied snapshot when available and their discrepancy. [AreaFibre](TriOctagon/AreaFibre.lean) classifies the exact zero-discrepancy case when the index is valid.

* If one predicted area is nonzero, the discrepancy vanishes exactly when a **unique real 2 × 2 matrix of determinant one** sends every predicted real–imaginary pair to its supplied counterpart. The proof recovers the matrix from the two independent channels and shows that its action on the third is forced.
* For any such pair, shears can make the first channel arbitrarily large with exactly the same areas. The new snapshot has a different Gram diagonal and cannot be a common rotation.
* In the degenerate case, all areas vanish exactly when all channels are real multiples of one complex vector. This includes the zero state.

Equality of both planar components of W and the total Γ is equivalent to equality of the whole area matrix. These conclusions apply to the **area comparison**. The separate S field of a full snapshot can detect the shear.

### Can three channel intensities fill in the missing information?

[AreaForecast](TriOctagon/AreaForecast.lean) shows that they can when every pair of channel vectors is linearly independent over the reals. Write \(A_{ij}\) for signed area and \(S_{ij}\) for the real dot product. A third vector \(k\) gives

\[
2 A_{kj} A_{ik} S_{ij} =
 S_{kk} A_{ij}^2 - S_{ii} A_{kj}^2 - S_{jj} A_{ik}^2 .
\]

Thus the three powers and signed areas recover every entry of the complex Gram matrix. This determines the state up to a common rotation, and hence the next Gram matrix whenever every prestage channel is nonzero.

With a repeated direction take \(x=(1,1+i,1)\) and \(y=(1,-1+i,1)\). They have equal signed areas and equal channel powers. For well \(k_0=1\) their first-channel powers after one native update differ by \(4g(1-g)\), independently of the onsite coefficient and phase strength. At \(g=1/5\) the difference is \(16/25\). The off-diagonal entry \(S_{01}\) already distinguishes these inputs. This is a constructed test of a reduced reading. The full snapshot keeps the extra information.

## When all three areas disappear together

For \(d=2^{-n}\), take the three exactly representable channels
\[
z_j=(1+jd)+i(1+(j-1)d),\qquad j=0,1,2.
\]
Each exact area \(A_{ij}=(j-i)d^2\) is nonzero for different indices. Thus \(C=(1,-2,1)d^2\) and the exact recovery condition above holds.

[AreaRounding](TriOctagon/AreaRounding.lean) checks both products on the normal binary64 grids with round-to-nearest, ties-to-even. At \(n=26\) each pair still has different products. At every integer \(27\le n\le52\) the two products round to the same value in all three pairs. Subtraction returns zero. This is cancellation near one, far from underflow. The result applies to the separate products in [the chiral readout](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/readouts.py#L7).

One diagnostic survives. For \(28\le n\le52\), [AreaResidual](TriOctagon/AreaResidual.lean) verifies the rounded intensity equals the rounded imaginary part of the bilinear square. Their squared terms cancel. The real part is exactly \(6d\). With the computed \(C=0\), the residual is therefore **\(-36d^2\)**. This proof models each compensated sum by a single nearest-even rounding of its exact sum of already rounded inputs. It does not verify Python's summation implementation or every operation in the observer.

A separate check with the [pinned observer](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/axial_observables.py#L186) on Python 3.11.15 reproduced the collapse. Among its seven top-level residuals, only the bilinear one was nonzero for \(28\le n\le52\). At \(n=27\) the Gram residual was nonzero too. To replicate in the pinned physics checkout with the torment environment active, use the following read-only check.

```python
from kernel_physics.api import axial_snapshot

for n in range(25, 53):
    d = 2.0**-n
    s = axial_snapshot([complex(1+j*d, 1+(j-1)*d) for j in range(3)])
    expected = (d*d, -2*d*d, d*d) if n < 27 else (0., 0., 0.)
    assert s.C == expected
    assert s.residuals.bilinear != 0
    if n >= 28:
        assert s.residuals.bilinear == -36*d*d
```

## Reassessing the frozen atlas

[AtlasScope](TriOctagon/AtlasScope.lean) joins the two independently checked [v0.2 tables](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/completeness/v0.2/TRIOCTAGON_CURRENT_KERNEL_MATHEMATICAL_COMPLETENESS_REVIEW_v0.2.md#L139) by row. Every key has at least one atlas citation. The supplement and result citations pick out precisely the eight reassessed rows. Every such row has direct coverage and full depth.

The two reported totals of 47 have only **46 rows in common**. A04 is direct with sufficient depth. A05 is embedded with full depth. Of 27 distinct rows citing entries 07 or 08, four also cite 09. The prior runtime caveats stand. The frozen O01, O02 and O03 rows retain different evidence and current dispositions. [AtlasWitness](TriOctagon/AtlasWitness.lean) verifies exactly one paired revision and one passing row receipt for every declared key. The coverage claim is exact at the level of this frozen census. These are theorems about the [transcribed records](EVIDENCE.md). They leave historical and software judgments with the review.

## Two January compression rules

[January](TriOctagon/January.lean) checks [SRG Origins §7.3](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_ORIGINS_FROM_GEOMETRY_TO_RECURSION/publication/v0.1.1/manuscript/SRG_ORIGINS_v0.1.1.tex#L985) for arbitrary positive clipping level and positive offset ε. At opposite nonzero inputs the paper outputs multiply to one. Signed compression instead reverses the output sign. Both modes identify distinct magnitudes on the upper plateau.

Signed compression is discontinuous at zero. Paper compression is continuous there exactly for ε = 1. In that case the adjacent formulas are 1 + x on the right and 1/(1 − x) on the left. The first derivative is continuous through zero with value one. Its one-sided derivatives are 2 on the left and 0 on the right, ruling out a second derivative. A zero gain makes the complete composition constant. The [worked 3 × 3 example](TriOctagon/OperatorHistory.lean) uses ε = 10⁻⁹.

The mathematical distinctions above do not establish who chose each historical rule or why.

## The Tower II diagnostic

[Equation (29)](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_ORIGINS_FROM_GEOMETRY_TO_RECURSION/publication/v0.1.1/manuscript/SRG_ORIGINS_v0.1.1.tex#L1102) samples the static zeta expression at assigned frequencies. [TowerZeta](TriOctagon/TowerZeta.lean) gives the exact strict diagnostic cutoff \(\omega_0\varphi^{-199/200}\). It lies above the pole at \(\omega_0/\varphi\). At the cutoff the continued expression is already positive and finite, while the historical guard still declines the reading. Lean uses an absent value to represent the skipped diagnostic.

At band \(n=-2\), analytic continuation gives \(-1/(12\pi e\varphi)\), again outside the software guard. Every nonnegative band passes, samples \(\zeta(2n+3)/(\pi e\varphi)\) and the sequence tends to \(1/(\pi e\varphi)\). This limit runs over frequency labels. The [row update](TriOctagon/TowerRow.lean) uses no zeta value.
