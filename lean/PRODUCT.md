# Fixed SRG product and extraction

[Lean module](TriOctagon/Product.lean) · [Atlas 08 §§7–14](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_08_boundary_srg_handoff/TRIOCTAGON_ATLAS_08_BOUNDARY_SRG_HANDOFF_SOURCE_PACKET_v0.1.md)

Run `lake build TriOctagon.Product` from the `lean` directory. Declarations use `TriOctagon.Product`.

The optional SRG preparation uses two helicity-major blocks of three complex values. Each transfer applies $A$ to each block and mixes the two blocks by $B$ at each channel. Both maps are fixed and complex-linear. Extraction uses $E_\chi\psi=\bar\chi_0\psi^{(0)}+\bar\chi_1\psi^{(1)}$.

- `bra_of_unitary` derives $\chi^\dagger B=\mu\chi^\dagger$ from preservation of the complex inner product, $B\chi=\mu\chi$, and $|\mu|^2=1$. The same eigenvalue appears in both equations.
- `extraction` uses only that bra identity and linearity. For every six-component input and every natural count, including zero, $E_\chi U^n\psi=\mu^n A^n E_\chi\psi$ with $U=B\otimes A$.
- `right_eigenvector_insufficient` gives a counterexample. The shear $(x,y)\mapsto(x+y,y)$ fixes the first basis vector, yet extraction of its first coordinate fails the corresponding bra identity.
- `prepared_extraction` and `orthogonal_preparation` give the result for $G(x\otimes f)$ and show that an exactly vanishing overlap stays dark for this extraction at every count.

For the prepared handoff, `FourierCycle` takes the three source shifts $Af_0=qf_1$, $Af_1=qcf_2$, $Af_2=rcf_0$ as hypotheses. For $n=3m+j$ and $j=0,1,2$, `handoff` proves

$$
E_\chi U^n G(x\otimes f_0)
=G(\chi^\dagger x)\mu^n(rq^2c^2)^m F_j,
\qquad (F_0,F_1,F_2)=(f_0,qf_1,q^2cf_2).
$$

[Helicity](TriOctagon/Helicity.lean) multiplies the two factors in the recorded order. It proves unitarity for any real angles, derives the left identity from a normalized right eigenvector and specializes to the fixed fraction 61/250. For nonzero A, one-step reduction at every input is equivalent to the left identity. The first coordinate vector fails that test at the prescribed angles.

## From the four stages to the three shifts

[Bridge.lean](TriOctagon/Bridge.lean) now proves the shift premises directly from the [adopted operator forms](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/FINAL_MATHEMATICAL_BRIDGE/publication/v0.1/SRG_FINAL_MATHEMATICAL_BRIDGE_v0.1.md#L93). In `factor` the order is RPCO, flip, TGMO and REFU. Each core operator applies one gain to the balanced component and another to its complement. The channel phase uses the inverse primitive third root. The proof applies to arbitrary inputs in the stated helicity-major order.

`normalized_cycle` gives the three shifts on the normalized basis. `expand` decomposes any input, so `channel_cube` establishes $A^3=rq^2c^2 I$ on **all** channel vectors. `fixed_handoff` combines these results with the helicity theorem. `right_inverse` and `injection` also check the explicit map back into six coordinates along a normalized eigenvector.

For the [lens preparation](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/FINAL_MATHEMATICAL_BRIDGE/publication/v0.1/SRG_FINAL_MATHEMATICAL_BRIDGE_v0.1.md#L73), `lens_output` proves uniqueness under the declared area budget, equal coherent channels and nonnegative common gain. With zero incident field, the prepared output is unique even though many gain values can give it.

The projector gauge and numerical guards remain outside these statements. The count advances the fixed SRG transfer only. Native dynamics and physical interpretations of helicity are separate.
