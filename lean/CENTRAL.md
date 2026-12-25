# Central sections, the Z clock and chirality

These four modules use [Central Geometry, Z and Chiral Response v0.3](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_GEOMETRY_Z_CHIRAL_RESPONSE/publication/v0.3/manuscript.tex). Proofs are in `TriOctagon.Central`. The first two results concern the geometry and a frozen observer. The last concerns a native synchronization substep.

## CZ-01 · Area along the twelve edges

[Throat.lean](TriOctagon/Throat.lean) · [Section vertices and area](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_GEOMETRY_Z_CHIRAL_RESPONSE/publication/v0.3/manuscript.tex#L259)

The proof starts from the two shifted section factors S and D in the crystal module. `sectionArea` sums six oriented pairs of edges, S to D and D to the next S. `next_six` closes the cycle. `first_det`, `second_det` and `positive_wedges` calculate the wedge contributions for both hands. `area_identity` reduces their shoelace sum to the paper’s quadratic. `actual_twist` maps the physical offset interval into the allowed dimensionless range.

For positive upper radius and the stated twist range, `throat` proves an interior minimum of at least half the positive base area, strict uniqueness, and the strict maximum of the complementary host area. `throat_height` identifies its height. This calculation uses the paper’s section vertices and the host area $\sqrt3/4$. It does not independently prove a global embedding of the crystal surface or a fluid-flow model.

## CZ-02 · Frozen contact and sampled contact

[ContactThreshold.lean](TriOctagon/ContactThreshold.lean) · [Contact theorem](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_GEOMETRY_Z_CHIRAL_RESPONSE/publication/v0.3/manuscript.tex#L552)

`frozen_threshold` takes the preceding contact profile as input. It requires continuity, period $π/3$ and the pointwise clearance $a/2<T(φ)<h$. Maximizing the continuous ratio of harmonic to profile on a compact interval gives an attained minimum $B$ of the reciprocal on positive lobes, with $a/2<B<h$. The intermediate value theorem gives contact for every positive amplitude precisely when it is at least $B$.

`clock_contacts` computes the complete finite set at twelve angles for the default lock $0.244$. The negative half uses azimuth shifted by $π$. The proof reduces all samples to four signed choices, two possible denominators on each half. It assumes positive sixfold profiles and does not reconstruct those profiles from the faces or guarantee that every amplitude can be realized by a particular state.

## CZ-04 · One native synchronization

[ChiralStep.lean](TriOctagon/ChiralStep.lean) · [ChiralDomains.lean](TriOctagon/ChiralDomains.lean) · [Finite-step criterion and domains](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/CENTRAL_GEOMETRY_Z_CHIRAL_RESPONSE/publication/v0.3/manuscript.tex#L986)

`native_pair` starts from any nonzero-component complex prestage with real lifts. It derives both simultaneous relative-phase updates using the actual `Native.kick`. `finite_step` proves that the weighted expression equals the change of squared chiral magnitude, with all three components of the real cross product. `magnitude_criterion` proves the sign equivalences for magnitude itself.

`phase3`, `phase4`, `radii3`, `radii4` and `Λ` specify the exact closed Cartesian products in the paper. Bounds follow from sine monotonicity, the basic cubic lower bound on sine, the quadratic lower bound on cosine, and outward rational inequalities. This proof obtains the stated margins with looser intermediate angle bounds than the source.

| Theorem | Conclusion |
|---|---|
| `gain_bound` | The third angle box gives a weighted lower bound for any positive radii. |
| `uniform_gain` | On the third full box the squared-magnitude change exceeds $0.00034$. |
| `loss_bound` | On the fourth angle box it is strictly negative for all positive radii. |
| `uniform_loss` | On the fourth full box it is less than $-0.00248$. |

The certified sign refers to the synchronized output relative to its own input. A trajectory reaching the required prestage boxes needs separate evidence. No four-update enclosure from CZ-03 is assumed or certified here.
