# Torus return and mirrored reception

[Run the observer](../notebook/047_Torus_Return/README.md) · [NGI 17 spring study](../experiments/NGI_17_Mirror/README.md) · [Theorem index](THEOREMS.md)

These eight modules add **107 named theorems**. They cover the mathematics of the proposed observer. Recorded Z values, simulation counts, chosen thresholds and timing assumptions have independent replay checks. The 236 original atlas claims keep their existing classification.

## From a welded shell to the return decision

| Module | Count | What follows under its hypotheses |
|---|---:|---|
| [ReturnPorts](TriOctagon/ReturnPorts.lean) | 9 | Recentering the existing welded coordinates gives six centroids of radius 1/√6. Both path endpoints coincide with the specified triples for any integer winding. |
| [ReturnPath](TriOctagon/ReturnPath.lean) | 14 | The first and last tenths are radial segments. The middle 80% lies on the torus for nonnegative radii and side ±1. The azimuth advances by the signed number of 120° steps. |
| [ReturnZ](TriOctagon/ReturnZ.lean) | 10 | The signed macro harmonic transforms under 60°, 120° and 180° shifts with the specified scalar envelope. This calculation does not constrain every component of the combined Z vector. |
| [ReturnGates](TriOctagon/ReturnGates.lean) | 18 | In the reduced complementary sector chart, strict simultaneous availability is possible exactly above (1+√3)/3. The same threshold excludes blind angles when exceeded. A common fit below or at it has squared radius at most 1/12. An aligned 12-sample grid can hit all centers at scale 0.84 and the shifted grid can miss every one. |
| [ReturnTraffic](TriOctagon/ReturnTraffic.lean) | 19 | Direction, priority, instantaneous local and paired sign changes, simultaneous arrival and launch, and preservation of the packet ledger. Under two observed timing restrictions any number of local flips leaves a time-eligible route unchanged. |
| [ReturnIdentity](TriOctagon/ReturnIdentity.lean) | 10 | Squared complex overlap measures projection error on unit states. Some distinct signals are indistinguishable. Odd and even graph iterates at coupling 2/3 have the exact half-turn and identity forms respectively. |
| [MirrorControl](TriOctagon/MirrorControl.lean) | 15 | Rigid transformations preserve the empty diameter-ball test. Waist reflection commutes with planar spin. A half-turn around a horizontal axis reverses relative angular motion under conjugation. |
| [ContactBudget](TriOctagon/ContactBudget.lean) | 12 | With fair independent signs and guessing on a miss, coverage p bounds expected accuracy by (1+p)/2. Signed axial selection reduces to a clearance comparison under the stated positivity assumptions. Selected arithmetic contrasts follow from supplied counts. |

## Why a pole can reverse without changing reception

[The delay sweep](../notebook/047_Torus_Return/delays.csv) uses the same saved trajectory twice. At start 0° the [replay check](../notebook/TriOcta_Lab/tests/return-delays.mjs) verifies that all eligible upper ticks are multiples of four and all eligible lower ticks leave remainder three. Under precisely this assumption, `delay_class` forces a fixed flight delay to allow at most one direction of delivery. If the upper end sends, the delay must be 3 modulo 4. If the lower sends, it must be 1 modulo 4.

`source_unchanged` then inducts over any list of eligible meetings. Only the destination pole can reverse locally. The theorem `local_route_unchanged` lifts this fact to the actual destination letter. It applies to every prefix of the meeting history. A paired reversal can also affect the source. Changing the initial bearing to 30° on seed 24 violates the timing assumption and removes the guarantee.

## What still depends on the experiment

* The observer supplies the connectors, pole rule, delay and gates. Geometric placement and packet accounting establish no dynamics of a magnetic medium.
* [Finite arc checks](../notebook/047_Torus_Return/gates.md) compare the support chart to directed arcs and octagonal faces. The 37-site [spring test](../experiments/NGI_17_Mirror/README.md) uses a different definition of contact.
* [Recognition scores](../notebook/047_Torus_Return/identity.md) use full recorded dynamics. Correcting odd flights by the isolated graph is approximate in that setting. Even a perfect score cannot distinguish a packet from an exact copy.
* The [browser](../notebook/TriOcta_Lab/web/return.js), floating-point calculations, observed histories and empirical uncertainty are tested separately from the formal model.

Run `python verify.py` in this directory with the [Lean setup](README.md) to rebuild, check the index and audit dependencies.
