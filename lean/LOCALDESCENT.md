# Local descent around a positive triad

[NPC §3, Theorem 3.1](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_POTENTIAL_AND_CLOSED_COHERENCE/publication/v0.1/manuscript/local.tex#L19) is formalized by `TriOctagon.NormalForms.spectral_descent`. Build it with `lake build TriOctagon.NormalSpectrum`.

The inputs are a positive profile satisfying the exact fixed equations, a positive coupling \(g\), and the two strict spectral tests. The conclusion supplies a regular open neighborhood of the entire common-phase circle. Every point on the circle is fixed. Away from that circle, one complete `Native.step` strictly decreases the quartic onsite plus quadratic graph potential. The radius is unspecified. The theorem assumes a profile, and establishes neither continuation of a branch nor a global basin.

## Proof map

All five modules use the namespace `TriOctagon.NormalForms`.

| Module | Main results |
| --- | --- |
| [NormalForms](TriOctagon/NormalForms.lean) | `Profile` carries the exact fixed equations. `block p 1` is \(A_r\), and `block p 0` is \(H_r\). Real symmetric spectral decomposition proves `radial_drop` and `phase_drop` in the actual Hessian forms \(x^T(I-M)x\). `phase_shift` eliminates the common direction in the phase form. |
| [NormalSecants](TriOctagon/NormalSecants.lean) | `potential_secant` computes \(2[V(r+t w)-V(r)]=t^2\,\mathrm{gap}(t,w)\) exactly, including all higher terms. `pre_secant` factors the simultaneous prestage. `specialized` identifies the finite-domain potential when its constants are substituted. |
| [NormalSpin](TriOctagon/NormalSpin.lean) | `pair_secant` uses normalized determinants on nonzero prestages. `spin_exp` uses a continuous sinc extension. `full_secant` computes the exact complete step. `real_full` and `imag_full` evaluate its limiting secant, with the common phase term intact. |
| [NormalDescent](TriOctagon/NormalDescent.lean) | `strict_limit`, `uniform_gap`, `slice_drop` and `local_descent` pass from directional strictness to the full nonlinear neighborhood. |
| [NormalSpectrum](TriOctagon/NormalSpectrum.lean) | `response` proves \(H_r=I-gM_3\). `stable_from_spectrum` and `spectral_descent` take \(|\alpha|<1\) for every radial eigenvalue and \(|(1-9\lambda)(1-g\mu)|<1\) for every positive eigenvalue of \(M_3\). `circle_iff` identifies the common unit factors with \(e^{i\theta}\). |

The proof uses Cartesian displacements \(w=a+i b\). Thus \(b=R\phi\) at first order and the common phase direction is \(r\). Aligning channel zero with the positive real axis gives a section with \(b_0=0\). The imaginary update has the form \((1-9\lambda)H_rb+c r\). Only the quadratic form discards \(c r\). The proof does not assume the update preserves the section. Compactness of the unit directions in this section and continuity of the exact secants make the decrease uniform near the profile. Regular common-phase equivariance then extends it around the circle.

Unit-modulus normal multipliers are excluded. This is a local statement about the native potential. The separate finite-domain estimate, measured stability regions and physical interpretations have different premises.
