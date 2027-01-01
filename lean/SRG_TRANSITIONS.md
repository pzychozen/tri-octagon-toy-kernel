# Counting the inner marks at consecutive steps

[Research note](../notebook/SRG_33/euler/transitions/README.md) · [Offline comparison](../notebook/SRG_33/euler/transitions/compare.html) · [Scan](../notebook/SRG_33/euler/transitions/summary.md) · [Earlier Euler proofs](SRG_EULER.md)

Seven modules add 77 named theorems. The domain for both rules starts at step 3. Geometry alone includes step 2. All counts below concern ordered splits in the geometric fibre. A four-start fibre at the first overcount has two unordered atom lists.

| Module | Count | Main results |
|---|---:|---|
| [SRGInnerGap](TriOctagon/SRGInnerGap.lean) | 10 | inner_position and offset_le_step_iff classify offsets no larger than one step. seven_steps and the radius thresholds compare against 322. |
| [SRGEulerGap](TriOctagon/SRGEulerGap.lean) | 8 | closest_of_composite and consecutive_odd transfer seven_steps to the Euler minimizer. first_five, first_six and five_to_six distinguish the two stopping rules. |
| [SRGTransition](TriOctagon/SRGTransition.lean) | 14 | transition proves the simultaneous first events. four_three_iff gives the geometric converse. two_to_three and no_over_two handle the endpoint. inner_marks, after_mark, pythagorean and vertical_bounds give the positions and the height estimates. |
| [SRGReopening](TriOctagon/SRGReopening.lean) | 10 | reopens gives four geometric starts at every square step. three_steps handles 439 through 441. first_square_ratio proves minimality for square geometric steps. tight_square gives conditional uniqueness. another_ratio supplies a counterexample to global uniqueness. |
| [SRGVerticalGap](TriOctagon/SRGVerticalGap.lean) | 14 | vertical_iff classifies all later positive shortfalls for geometry. baseline, at_4691 and at_4829 locate the thresholds. |
| [SRGVerticalPrime](TriOctagon/SRGVerticalPrime.lean) | 13 | prime_exclusion bounds the squared separation in terms of the inner diameter when the least admissible length is prime. |
| [SRGVerticalEuler](TriOctagon/SRGVerticalEuler.lean) | 8 | prime_shortfall handles the exceptional case. atom_vertical_iff and both_panels establish the 51 later steps. atom_strict_improvement excludes equality. |

In these statements **Both** asserts that the given product is the first duplicated coefficient, that its square root is the least shared height, and that its fibre has the stated cardinality. **SquareRatio** asks for square step K and a positive separation S such that K²/S is an integer square greater than one. The first-square argument reduces the smaller candidates to a bounded table checked by the Lean kernel. The theorem concerns the geometric stopping rule.

For both panels, positive offset and vertical tests use the respective minimizing pairs in increasing order. Existence and the exact first fibres come from [SRGClosest](TriOctagon/SRGClosest.lean) and [SRGEuler](TriOctagon/SRGEuler.lean). The scans, decimal rounding and drawings are separate computational checks. The proof checker uses the [pinned project](README.md).
