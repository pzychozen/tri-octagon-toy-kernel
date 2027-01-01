# First shared heights and spectral tests

[Paper III](../notebook/SRG_33/sharing/paper_III.pdf) · [Addendum A](../notebook/SRG_33/shells/addendum_A.pdf) · [Earlier proofs](SRG_33.md) · [Full index](THEOREMS.md)

The first seven modules add 115 named theorems. At a fixed height one unordered split determines a radius. A shared height requires two different radii. Two reflected marks alone therefore do not suffice. The imported definition of the fibre comes from [SRGHilbert](TriOctagon/SRGHilbert.lean). The new lower bound does not depend on the previous triple classification.

| Module | Results | Look for |
|---|---:|---|
| [SRGShared](TriOctagon/SRGShared.lean) | 26 | shared_iff_radii, radius_gap, continuous_iff, shared_lower, at_bound_iff, eight_least, unit_least |
| [SRGFirstMarks](TriOctagon/SRGFirstMarks.lean) | 8 | full_fiber, three_marks, radius_position, same_stop and no_rim_label |
| [SRGClosest](TriOctagon/SRGClosest.lean) | 21 | first_least for every step above one, first_fiber, first_count, first_diameters and same_first_iff |
| [SRGFirstAtoms](TriOctagon/SRGFirstAtoms.lean) | 4 | atom_first_iff characterizes when all the first splits use atoms |
| [SRGLevelRank](TriOctagon/SRGLevelRank.lean) | 28 | levels_card counts real heights. rank_below_eight and rank_eight give 23 and 24. rank_iff settles the square family. |
| [SRGTwoBands](TriOctagon/SRGTwoBands.lean) | 16 | equal_bands_iff and rank_and_bands give the preceding-summit partition |
| [SRGFixedSummits](TriOctagon/SRGFixedSummits.lean) | 12 | first_rank_24_iff covers all steps. six_first_rank distinguishes the fixed fourth summit from the event. |

The next four modules add 79 named theorems. The hypotheses matter when using any implication in the supplement.

| Module | Results | Scope |
|---|---:|---|
| [SRGShellHecke](TriOctagon/SRGShellHecke.lean) | 34 | inversion assumes two traces. corrected_product assumes the Hecke laws. crossed_product, mirror_grows, bounded_iff and sigma_growth check recurrence and return controls. |
| [SRGSpread](TriOctagon/SRGSpread.lean) | 11 | bounded_iff equates uniform caps on spectral spread and first-moment sums for one fixed nonnegative sequence. deficit_bound takes two estimates on a common scale as hypotheses. |
| [SRGTraceTest](TriOctagon/SRGTraceTest.lean) | 13 | trace_identity, trace_test and polynomial_witness give a finite criterion for distinct nonzero reciprocal-conjugate nodes with positive weights. Equal paired weights give the Hermitian version. |
| [SRGAngularFlags](TriOctagon/SRGAngularFlags.lean) | 21 | registered_masks, exact_period, half_weight and total_weight check the Gray labelling and the arithmetic of signed contributions given the multiplicities. |

The [lattice computation](../notebook/SRG_33/shells/independent/theta/DERIVATION.md) and [integer interval certificate](../notebook/SRG_33/shells/certificate/CERTIFICATE.md) have their own checks. Modular transformations, the infinite analytic estimates, the identification of a physical observer and any all-orders conjecture lie outside these modules.

Run the pinned [repository verifier](README.md) from this directory with `python -B verify.py --prepare --staged` for a fresh checkout or `python -B verify.py --staged` with the dependencies prepared. The build imports all eleven modules and checks the index and declaration audit.
