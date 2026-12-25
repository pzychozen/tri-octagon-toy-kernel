# Which signs survive the axial observer?

**A nonzero area reading can have the correct sign while the sum of three such readings has the wrong sign.** The distinction matters when interpreting $Γ$ close to zero. [KERNEL-01](COVERAGE.md) stays partial. The following results cover exact equations, a specific rounding model, and separate evidence for package 0.2.0, axial API 1.0.0. No runtime changes are made.

## A sign reversal with all inputs near one

Take $t=2^{-28}$ and form three complex channels from the rows below.

| Channel | Real part | Imaginary part |
|---|---:|---:|
| 0 | 1 | $1+t$ |
| 1 | $1+9t$ | $1+2t$ |
| 2 | $1+5t$ | $1+2t$ |

Each input coordinate is exactly representable. AX01 first rounds each product of coordinates separately. It then subtracts the two products to get each oriented area, and sums the three areas. [AxialReverse](TriOctagon/AxialReverse.lean) checks the following reversal. In this table the unit is $t^2$.

| Quantity | Exact | Separately rounded products |
|---|---:|---:|
| $A_{12}$ | 1,073,741,832 | 1,073,741,824 |
| $A_{20}$ | 1,073,741,829 | 1,073,741,824 |
| $A_{01}$ | −2,147,483,657 | −2,147,483,664 |
| Sum | **+4** | **−16** |

Thus $Γ=+2^{-54}$ while the reported value is $-2^{-52}$. Even an exact sum of the three reported components gives the wrong sign. All six product roundings lie strictly inside their rounding cells, so this result is independent of the tie rule. The pinned Python observer returned the rightmost column in a separate local test. This example concerns the observer. It gives no evidence of a transition in the evolving system.

## Two ways to check a sign

1. **Check the size of the existing reading.** For one component, write $p,q$ for the two rounded products and $r$ for their rounded difference. [AxialError](TriOctagon/AxialError.lean) gives $2^{53}|r-A|≤|p|+|q|+|r|$. For the three components, sum those right-hand sides and add the absolute reported total. If this budget is strictly less than $2^{53}$ times the absolute reported total, the total has the correct sign. [AxialMargin.reliable](TriOctagon/AxialMargin.lean) uses exact real arithmetic for this comparison. An implementation would need to enclose the budget safely. An inconclusive test leaves the sign open.
2. **Measure the triangle from one vertex.** In exact arithmetic $Γ=A(v_1-v_0,v_2-v_0)$. The [centered comparison](TriOctagon/AxialRecenter.lean) evaluates the four coordinate differences, then the two products and their difference. For each input coordinate pair $x,y$ on the grid, $|x-y|≤\min(|x|,|y|)$ suffices to make subtraction exact. If this holds for all four differences, a nonzero result has the correct sign. In the example it recovers $+2^{-54}$ exactly. Zero still needs care. This is an optional mathematical comparison with its own hypotheses.

### Rounding assumptions

[AxialGrid](TriOctagon/AxialGrid.lean) uses a deterministic nearest map with 53 significant bits, a minimum quantum of $2^{-1074}$ for binary64, and no upper exponent cutoff. [AxialExists](TriOctagon/AxialExists.lean) proves existence, and [AxialUnit](TriOctagon/AxialUnit.lean) checks individual rounding cells. The interpretation is restricted to finite successful evaluations, with each product and subtraction and the final sum rounded from its exact real input. The size estimates require normal results or exact zeros at the covered operations. These are explicit hypotheses about the implementation, including the sum routine.

Nearest rounding is monotone. A nonzero individual difference therefore has the correct sign. The subtraction reports zero exactly when the two rounded products agree, which need not mean equality before rounding. The earlier [collapse family](TriOctagon/AreaRounding.lean) makes every off-diagonal area vanish together.

## How many terms does the exact forecast need?

[AxialProgram](TriOctagon/AxialProgram.lean) expands the matrix multiplications of [AX02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/axial_observables.py#L229-L273). It checks the prestage, the independent congruence $MAM$, and the sum of the five amplitude and two phase terms in source order. The diagonal $D$ uses the old symmetric matrix. The angle difference and the two phase terms use the common prestage. The observer needs no successor state.

[AxialUnique.identify](TriOctagon/AxialUnique.lean) proves **all seven constant weights are forced to be one**. The test uses only entry $(0,1)$, with all wells equal to 2.

| State | Parameter triples $(ε,g,λ)$ |
|---|---|
| $(1,i,0)$ | $(1,0,0),(2,0,0),(0,1,0),(0,2,0),(1,1,0)$ |
| $(1,\exp(iπ/6),1)$ | $(0,0,π/3),(0,0,π/6)$ |

The first five tests separate the two linear, two square and one mixed coefficients. The last two separate existing-area and symmetric-pair phase contributions. These are algebraic probes, outside the usual scan in some cases. Uniqueness concerns constant linear weights on this particular list of terms. Equivalent formulas and vanishing terms at particular parameters remain possible.

## Reproduce

From the Lean directory, run `lake build TriOctagon.AxialUnique TriOctagon.AxialMargin`. For the separate [source check](check_axial.py), point Python at [the pinned physics checkout](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7).

```text
python -B check_axial.py PATH_TO_PHYSICS
```

This read-only check normalizes CRLF, checks ten Git blob identities and the frozen reference digest, compares the two facade routes and adjacency guard, checks selected source expressions, expands the ordered amplitude words, checks all 72 entries from eight fixed reference cases and reproduces the reversal. It never imports the supplied checkout. The fixture test compares the printed oracle values with rational arithmetic at absolute tolerance $10^{-85}$.

Separately, in a trusted clean Git checkout of the same revision with original LF endings and its test dependencies, `python -B -m unittest kernel_physics.tests.test_axial_observables` passed all 18 tests, including record compatibility and passive trajectory checks. Selected syntax, tests and the Lean model leave the Python interpreter, libraries, exception paths, binary64 correspondence and provenance outside the proof.
