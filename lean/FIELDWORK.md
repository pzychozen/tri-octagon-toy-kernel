# Static field work in GM01

[GM01, E11](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM01/GRAVITY_AND_MAGNETISM.md) · [Point forces and mechanical work](MOMENTLAW.md)

Run `lake build TriOctagon.FieldWork` from `lean`. This includes `TriOctagon.Decay`.

## The surface term

The product of a gravitational potential decaying as $1/r$ and a gradient decaying as $1/r^2$ can have an absolutely divergent integral in three dimensions. [Decay.lean](TriOctagon/Decay.lean) avoids requiring that product to be integrable. `flux_zero` slices space into lines parallel to the differentiation direction and applies the fundamental theorem on each line with zero limits at both ends. Fubini then gives zero integral of the directional derivative. `parts` applies this to $fg$ when the two differentiated terms are integrable and the product vanishes at both ends of every coordinate line in use.

## Both signs and factors of one half

[FieldWork.lean](TriOctagon/FieldWork.lean) uses $k=4\pi G_N$, $\mu=\mu_0$ and $B=\nabla\times A$. The potential variations are $\Phi+t\psi$ and $A+tW$. `polynomial` differentiates the exact integrated quadratic in $t$ at zero. `gravity_parts` and `curl_parts` implement the opposite signs of the adjoints of gradient and curl. The resulting `gravity_variation` and `magnetic_variation` are

$$
\delta E_g=\int(-\Delta\Phi/k+\rho)\psi,\qquad
\delta E_m=\int [\nabla\times(B/\mu-M)]\cdot W.
$$

Under the corresponding pointwise static equations, testing against $\Phi$ and $A$ gives `gravity_half` and `magnetic_half`,

$$
E_g=\tfrac12\int\rho\Phi,\qquad E_m=-\tfrac12\int M\cdot B.
$$

`GTest` and `MTest` list differentiability, integrability and boundary hypotheses explicitly. These results assume admissible fields and tests. They leave existence and uniqueness of field solutions open.

`remove_self` expands the combined half pairing of two superposed distributions, subtracts the two self energies and obtains the single-counted E9 potential used by [Forces.lean](TriOctagon/Forces.lean). Its two cross integrals are evaluated in the stipulated point approximation. This step has no finite-size error estimate. All of these equations belong to the added static model.
