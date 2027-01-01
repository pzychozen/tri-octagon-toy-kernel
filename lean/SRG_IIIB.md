# Addendum B in Lean

[Paper](../notebook/SRG_33/mirror/addendum_B.pdf) · [Research and reproduction](../notebook/SRG_33/mirror/README.md) · [Paper III and A](SRG_III.md) · [Index](THEOREMS.md)

There are 41 new named theorems. All three modules enter the standard import root and declaration audit.

## [SRGMirror](TriOctagon/SRGMirror.lean) · 14

* factor_reflection, doubled, normalized, weight_independent and fixed_iff check the affine and polynomial identities. isolate_orders subtracts the extra zero orders under its stated assumptions. regular_ratio gives the quotient identity where the two denominators are nonzero.
* period, translate and global_growth show that the shifted reciprocal identity yields period 22 and turns one vertical strip bound into a global polynomial bound. rigidity uses the polynomial-growth form of Liouville's theorem and the absence of a polynomial root. It assumes an entire regular extension Q, its reciprocal relation everywhere, the stated strip bound and Q(1) = 1.
* lone_zero proves the line conclusion under reflection and uniqueness in a box. mixture deduces two real zeros of each indicated weighted sum from the endpoint estimates, signs, symmetry and continuity.

The lattice transformation, Euler–Maclaurin estimates, gamma formulas, residue calculation, removable singularities, winding counts and numerical margins are supplied separately. This module proves conditional implications. It does not formalize a complete zeta continuation or the Riemann hypothesis.

## [SRGMovingObserver](TriOctagon/SRGMovingObserver.lean) · 12

reciprocal, on_circle_iff, test_pair and dilated check the algebra of the two controls. phase and equal_power use the character law and a unit phase. equivariant_history and whole_history apply to an arbitrary translation-equivariant update on a finite abelian grid. observer transports the evaluation point in the opposite direction from the argument shift. one_cell verifies the two rational values in the stated six-residue table on the 24-column grid. The trigonometric interpolation and equivariance of the particular nonlinear update are derived in the [observer note](../notebook/SRG_33/mirror/observer/OBSERVER.md).

## [SRGGram](TriOctagon/SRGGram.lean) · 15

orbit derives the Gram law from an inner-product preserving operator. identity, positive and individual give the real Toeplitz form and scalar bounds, and no_cyclic excludes a return at lag 24 given strict inequality. triangle, triangle_bound and triangular_moment give the double telescoping identity. triangle_cost uses a numerical lower bound as a premise and forces the source bound above 113.87. schur, pivot_pos and width test the residual two-endpoint form with a strictly positive preceding variance. perturbed proves the lag change exceeds the interval when the certified width estimate holds.

The full predictor recursion, integer enclosure arithmetic, operator growth analysis and phase measure limits are explained in the companion notes. In particular the formal statements take the numerical margins as explicit inputs. No bound on every lag is asserted.

Run the [standard verifier](README.md) from here with `python -B verify.py --prepare --staged` for a new installation or `python -B verify.py --staged` with prepared dependencies.
