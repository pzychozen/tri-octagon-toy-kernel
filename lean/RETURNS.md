# Linear Bloch modes and finite phase returns

[Native response geometry, spectral blocks](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/spectral.tex#L85) · [Coherence returns, §§4–6](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/COHERENCE_RETURNS_AND_PHASE_REMAINDER_BOUNDS/publication/v0.1/manuscript/main.tex#L101)

These results concern different systems. The first studies a linearized response on a ring of $3q$ sites. The return theorems apply the actual nonlinear PHASE update on three sites at $\epsilon=1/10$, $g=1/60$, $\lambda=1/300$ and $k=(0.999,1,1.001)$.

Run `lake build TriOctagon.Bloch TriOctagon.SectorReturn` from `lean`. The second target builds all three return modules.

## NRG-05 · A non-real mode on every admitted larger ring

[Bloch.lean](TriOctagon/Bloch.lean) forms the matrix product of the two cell stencils. Its symbol `block` is the linear response specified in the source. The positive radii $a,b,c$ describe one repeating three-site background. The parameter $\ell$ denotes the synchronizer coefficient in the linearized stencil.

For unit cell phase $z$, `imaginary` computes the imaginary part of the middle characteristic coefficient directly from those matrices,

$$
-\frac{\ell g[\ell(1+3g)-g]\,(a-b)(a-c)(b-c)}{abc}\operatorname{Im}z.
$$

`coefficient` recovers that coefficient from the characteristic polynomial evaluated at $\pm1$. If all roots were real, both evaluations would be real. `obstruction` and `complex_mode` use this contradiction to obtain a non-real eigenvalue when the displayed quantity is nonzero.

For $q\ge3$, `larger_ring` selects $z=\exp(2\pi i/q)$. `lift_block` checks the two bonds crossing a cell boundary. `ring_mode` lifts a cell eigenvector to a nonzero $q$-periodic wave on integer-indexed cells. This establishes the larger-ring result for distinct positive radii and $g\ell[\ell(1+3g)-g]\ne0$. It leaves the degenerate cases open and makes no stability or physical wave claim.

## RET-02 · A return meeting the closed 60° sector is fixed

A finite return has $F^p x=\mu x$ for $p>0$ and $|\mu|=1$. Initial component moduli are at most three. The sector theorem requires nonzero prestages throughout that block.

1. [Returning.lean](TriOctagon/Returning.lean) proves `cap_return` with a direct upper bound. Any starting maximum above $\sqrt{1.001}$ would strictly decrease during the block, contradicting the returned moduli. This argument uses the component maximum norm and needs no lower amplitude cutoff.
2. [Sectors.lean](TriOctagon/Sectors.lean) proves `strict_stage` for nonzero rays. Every positive mixture enters the open interval between the original extremal rays if they differ. `interior_sync` keeps the simultaneous phase kicks in that interval, including when the starting width is exactly $\pi/3$. `strict_block` propagates the strict inclusion. In `aligned_return` the cosine of the extremal angle gap would then increase, contradicting invariance of the cross product $\overline{x_i}x_j$ under a shared unit rotation.
3. [SectorReturn.lean](TriOctagon/SectorReturn.lean) proves `minimum_return`. On an aligned return a positive minimum below $0.9$ would increase. The upper cap and this lower bound now place the state inside the previously proved [descent domain](TriOctagon/Relaxation.lean). `Sectors.fixed` uses regular equivariance to start at **any** stage meeting the sector, then follows the fixed state to the original starting point. The conclusion is $Fx=x$ and $\mu=1$.

## RET-03 · The three-step remainder

`Returning.prestage_cost` bounds the maximum coordinate displacement by $1001/10000$ times the input maximum. The phase kick has size at most $1/150$. `step_cost` combines these estimates to give $53717/500000$. In `triangle_cycle` three telescoping inequalities start at each of the three stages, with common rotations applied to wrapped edges. Selecting the largest stage cancels its nonzero norm. This route establishes the same scalar bound without assuming regularity.

`chord`, `angle` and `exclude_quarter` give

$$
|\mu-1|\le\frac{161151}{500000},\qquad
|\arg\mu|\le2\arcsin\left(\frac{161151}{1000000}\right),\qquad
\mu\ne\pm i.
$$

This excludes a three-step return with a quarter-phase multiplier under the stated initial bound. Other mechanisms for period twelve remain possible.
