# Six-ring phase response

[Lean module](TriOctagon/Response.lean) · [Observer derivation](../notebook/045_Science_Atlas/DESKTOP.md) · [Instrument](../notebook/TriOcta_Lab/web/atlas-desktop.js) · [Native Response Geometry §§9–10](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/spectral.tex)

Run `lake build TriOctagon.Response` from the `lean` directory. All declarations use `TriOctagon.Response`.

## What the block assumes

The six-ring extension repeats the radii $(1-\tau,1,1+\tau)$ twice with $g=(1-\tau^2)/4$. The wells vary with $\tau$ to keep this background fixed. The starting point is the paper's linearized phase prestage in the sector where the second cell takes the opposite perturbation. The minus signs across the cell boundary encode this choice. The harmonic kick follows the prestage, with detuning $d=3\lambda-1$.

`cancel_radii` justifies eliminating denominators for $-1<\tau<1$. At $d=0$, `rank_one_formula` derives

$$
J=\frac{\tau^2}{4}(1,-1,1)^\mathsf{T}(1+\tau,2,1-\tau).
$$

For nonzero $\tau$, `image_line` and `nonzero_response` show that every point of the line is reachable and the middle input basis vector has a nonzero response. `square_zero` proves $J^2=0$. `no_positive_metric` rules out any positive pairing that vanishes against zero and makes this block self-adjoint.

## The sign window

`characteristic_formula` expands the determinant from the three response columns. `scaled_formula` substitutes $d=u\tau^4$ and $\xi=w\tau^4$ before dividing out the overall factor $\tau^{12}$ for nonzero $\tau$. `depressed_form` verifies the instrument's discriminant formula. `discriminant_factor` writes the scaled discriminant as $(27/1024)u^3p_v(u)$ with $v=\tau^2$.

For $0\le v\le 1/400$, `slope_bound` and `decreasing` use a divided difference of $p_v$ over the whole interval $[-1,1]$. `unique_crossing` proves there is exactly one zero $c$ of $p_v$ in $(1/2,1)$. `sign_window` establishes all three cases.

| Scaled detuning in $[-1,1]$ | Scaled discriminant |
|---|---|
| $u<0$ or $c<u$ | Negative |
| $u=0$ or $u=c$ | Zero |
| $0<u<c$ | Positive |

At $\tau=1/1000$, `bracket_fixed` certifies $0.698365<c<0.698366$ by exact rational evaluations. The observer uses $0.001\le\tau\le0.05$. Although the scaled polynomial extends to $\tau=0$, the change of spectral variable degenerates there.

[Unfolding.lean](TriOctagon/Unfolding.lean) now supplies the root classification. It first produces a real root by an intermediate value argument. The remaining quadratic splits according to the sign of the cubic discriminant. `unfolding` applies the result to the original characteristic polynomial for 0 < |τ| ≤ 1/20 and −1 ≤ u ≤ 1/2. A negative u gives a nonreal conjugate pair, a positive u gives three distinct real roots, and at zero `jordan` provides invertible coordinates in which the block sends (x,y,z) to (y,0,0).

`fixed_background` checks the prescribed background in the nonlinear recurrence. The response proof takes the two supplied linearized phase operators as its starting point. Deriving that linearization, analyzing the other cell sector, determining the Jordan structure at the second zero and testing nonlinear stability remain separate tasks.
