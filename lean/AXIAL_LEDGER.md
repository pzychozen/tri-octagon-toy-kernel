# Exact axial source accounting

[Paper G, §3](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex#L122) · [KERNEL-01 observation contract](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/K0_AXIAL_OBSERVATION_EXTENSION_v0.1.md) · [AxialLedger.lean](TriOctagon/AxialLedger.lean)

Run `lake build TriOctagon.AxialLedger`. For any exact complex triad and real coefficients, set \(A_{ij}=\operatorname{Im}(\overline{x_i}x_j)\), \(S_{ij}=\operatorname{Re}(\overline{x_i}x_j)\) and \(D_{ii}=k_i-|x_i|^2\). The graph operator L is symmetric.

`AxialLedger.five` gives the prestage change

\[
\epsilon(DA+AD)+g(LA+AL)+\epsilon^2DAD+\epsilon g(DAL+LAD)+g^2LAL.
\]

`pair_rotation` gives both components of the pair rotation. `two` adds \(\widetilde A_{ij}(\cos d_{ij}-1)\) and \(\widetilde S_{ij}\sin d_{ij}\), where \(d_{ij}=\delta_j-\delta_i\) uses the native prestage angles. These identities include zero components under the native convention.

`change` takes only the initial triad and parameters. `seven` proves that it equals the full step's signed area change. `linear` and `prediction` give the resulting three C components, two horizontal W components and Γ. The vertical W component is identically zero in this frame. [Readouts](TriOctagon/Readouts.lean) covers reconstruction and snapshot identities.

These are the mathematical parts of KERNEL-01. Package and API versions, Python immutability, absence of side effects in an installed program, floating-point residuals and the parentage of supplied samples require separate engineering evidence.
