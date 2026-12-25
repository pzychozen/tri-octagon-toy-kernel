# Two tests on the native amplitude stage, and one on a frame

## The first two updates

[Delayed.lean](TriOctagon/Delayed.lean) derives the [delayed mean formula](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/COLLECTIVE_TURNING_AND_COHERENT_RELAXATION/v0.1/main.tex#L239) from two applications of the native step. Fix the entrance, wells and onsite coefficient. Switch synchronization off. At the first update the graph changes individual channels but its sum vanishes. At the second update the cubic onsite term sees the changed channels. The exact mean difference from $g=0$ is

$$
gP_1+g^2P_2+g^3P_3.
$$

`second_mean` gives each coefficient. Zero coefficients are allowed. The proof does not extend the first-step cancellation to a synchronized output.

## Which unitary transformations commute?

[Monomial.lean](TriOctagon/Monomial.lean) tests the [phase-off symmetry proposition](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SU3_CP_CHIRALITY_REASSESSMENT/v0.1/source/SCC01_SU3_CP_CHIRALITY_REASSESSMENT_v0.1.tex#L305) against every input. Doubling an input isolates the degree-three term. If the onsite coefficient is nonzero, each nonzero entry of a commuting unitary matrix has modulus one. The sum of the squared moduli in each row is one. This leaves a permutation with a unit phase per row.

With nonzero graph coupling, testing the coordinate vectors forces all these phases to agree. The permutation must also preserve the wells. This is a necessary condition, scoped to the amplitude stage.

## Tilted columns

[Tilt.lean](TriOctagon/Tilt.lean) uses the [specified orthonormal frame](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SU3_CP_CHIRALITY_REASSESSMENT/v0.1/source/SCC01_SU3_CP_CHIRALITY_REASSESSMENT_v0.1.tex#L193), absorbing the phase of the second transverse basis vector into that coordinate. The transverse angle $h$ is arbitrary, covering both printed choices. The tilted column can use **any** unit complex transverse direction. `literal_direction` includes the equal-modulus phase pair used in the paper.

The two squared overlaps with the tilted column sum to $\sin^2\varepsilon$. All three columns are orthonormal exactly when $\sin\varepsilon=0$. This checks the literal construction. It does not infer an intended replacement from its failure.
