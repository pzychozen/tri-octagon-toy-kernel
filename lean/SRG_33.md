# Lean proofs for Three starts and the signed twelfths

[Read the papers](../notebook/SRG_33/README.md) · [Theorem index](THEOREMS.md) · [Lean setup](README.md)

These seven modules add **165 named theorems**. Open a module to see the hypotheses, definitions and proofs. A formal implication leaves the choice of physical premises open.

| Module | Count | What to look for |
|---|---:|---|
| [SRGHilbert](TriOctagon/SRGHilbert.lean) | 42 | `count_at_height`, `height_33_is_least` and `lengths_33` cover the classification, the first triple and the factorization lengths of powers of 33 in the companion monoid. `triple_at_33_iff` allows moduli 4 and 8. Only 8 survives the minimality test in `first_modulus_iff`. |
| [SRGContrast](TriOctagon/SRGContrast.lean) | 25 | `common_iff`, `normalized_span`, `axis_gap`, `bridge` and `twelfth_obstruction` separate the comparison operator, signed ruler, unoriented axes, exponent map and integer obstruction. |
| [SRGMarks](TriOctagon/SRGMarks.lean) | 7 | `counts`, `low_modes`, `eighth_separates` and `recover_weights` concern labelled marks, complex phases and calibrated weights. |
| [SRGObservation](TriOctagon/SRGObservation.lean) | 24 | `all_heights_iff`, `agree_iff_adaptive`, `port_agree_iff_linear` and `quadratic_separates` specify permitted experiments, the hidden return and a separating pulse. A threshold example hides a difference for an arbitrarily long finite interval. |
| [SRGRigidity](TriOctagon/SRGRigidity.lean) | 10 | `polynomial_certificate` and `two_insufficient` formalize the three-point test on the symmetric triple for polynomials with nonnegative coefficients. The paper treats arbitrary triples by strict convexity. |
| [SRGSpectrum](TriOctagon/SRGSpectrum.lean) | 30 | `neumann`, `mass_cubic`, `finite_signed_gap`, `signed_gap_limit`, `triple_max` and `calibration_unique` prove results about the chosen modes, the finite gap, its limit, circle geometry and the calibration equation. |
| [SRGThreeWay](TriOctagon/SRGThreeWay.lean) | 27 | `intersection_iff`, `strict_minimum`, `fixed_excludes_endpoints` and `log_three_control` concern the real domain, the stationary point, finite gain and an exact control. |

## Scope

The proofs check stated mathematical results. They do not certify the entire text of the papers. Examples of work outside the formalization include the historical source audit, identification of the plotted marker, the full weighted circle argument, special-function references and physical interpretations. In particular the count of labelled roles gives no independent evidence for an experienced reality. The model of an inaccessible return path is an added assumption.

## Verification

From this directory run the repository verifier in its pinned Lean environment. The second command below runs the build and declaration audit. The `--staged` option limits concurrent memory use.

~~~cmd
conda activate torment
python -B verify.py --staged
~~~

The release check counted 5,752 named public theorems in 677 modules. The audit also includes generated auxiliary declarations. Regenerate the index after editing a proof with `python -B verify.py --staged --write`.
