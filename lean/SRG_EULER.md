# Hilbert atom factorizations and the first overcount

[Two-page note](../notebook/SRG_33/euler/SRG_First_Euler_Overcount.pdf) · [Successor theorem](../notebook/SRG_33/euler/successor.pdf) · [Independent derivation](../notebook/SRG_33/euler/FIRST_OVERCOUNT.md) · [Paper III](SRG_III.md)

## [SRGEuler](TriOctagon/SRGEuler.lean) · 40 named results

Good k l means every entry of a list is a Hilbert atom. Over k n requires two lists with product n which are inequivalent under permutation. Prior atomicity gives existence for every nonunit. Thus the first Over event corresponds to the first duplicated coefficient, without constructing an analytic Euler product.

* unique_below, lower and first_over_eight give the geometric lower bound and its sharp value 1,089 at step eight. only_two classifies the lists there.
* first_shared_agrees uses the Paper III closest-factor classification and proves equivalence with compositeness of k+1, for k greater than one.
* inverse_residue_minimum and exists_first give the least duplicate as the minimum over inverse residues, with existence for k at least three. The set Candidates allows both orders of a pair. inverse_pair_unique proves uniqueness up to that exchange.
* atomic_spacing, first_over_fiber, first_over_count, first_over_two_radii and first_over_exact_two give the dimensions of the first event, including arbitrary atom lists, all ordered starts and all radii.

## [SRGSuccessor](TriOctagon/SRGSuccessor.lean) · 12 named results

* first_gap exhibits the radius difference in the full fibre. summit reduces a diagonal start to a balanced candidate. small_inverse, odd_descent and even_descent exclude competing minima. balanced_minimum handles the exceptional arithmetic case at step 30.
* gap_plus_one proves the integer equivalence. height_identity checks the real square root identity, with the progression unit fixed. These assertions concern the first Euler overcount, which can occur after the first shared geometric height.
* step_sixteen, step_thirty_two and three_eleven_iff locate the inverse pair 3 and 11. Eligibility already requires k greater than 11.

These modules prove finite-list and geometric statements for arbitrary steps. The formal Dirichlet-series interpretation, signed correction exponents, Catalan-number identity, simulations and physical interpretations are outside the modules. The [standard audit](README.md) checks imports and exported declarations. See the [theorem index](THEOREMS.md).
