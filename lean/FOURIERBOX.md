# The second GM02 gain box

[FourierBox.lean](TriOctagon/FourierBox.lean) · [Work and gravity box](WORK.md) · [Normalized load ranges](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/03_feedback.tex#L93) · [Source certificate](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/07_bounds.tex#L17)

Run `lake build TriOctagon.FourierBox` from `lean`.

For equal neutral stores, zero baseline mass, identity poses and the specified identical Fourier preparations, **TriOctagon.FourierBox** certifies exactly one pair of gains in $[1/2,3/2]^2$ for $0\le a_L\le1/4$ and $0\le b_L\le10^6$. This holds for every unit centre line. `straight_load` keeps the entire segment to zero load within this domain.

### Proof route

1. `native_path` evaluates the intensity and both axial components at every point of the frozen path from the [native input to its updated state](TriOctagon/Magnetic.lean). `normalized_pair` checks the pair energy with the physical coefficients collected into the two loads.
2. `pair_formula`, `derivative`, `exchange` and `integrated` give the exact line work. Writing the nonconstant part of the symmetric pair polynomial as $p(x+y)+q(x^2+y^2)+rxy+s(xy^2+x^2y)+t x^2 y^2$, the first line work is

$$
L(x,y)=p+qx+ry/2+s(y^2+2xy)/3+txy^2/2.
$$

3. `unit_direction`, `limits` and `work_bound` bound the five coefficients for the full range. They imply $|L|\le37/120$ on the box. The fixed-gain residual is $x-1+L(x,y)/2$.
4. `symmetric` subtracts the two residuals. Their difference factors as $x-y$ times a strictly positive coefficient. Every solution in the box therefore satisfies $x=y$. `strict` and `unique_pair` prove strict increase and a sign crossing on that diagonal. This uses divided differences and continuity directly.
5. `positive_range` gives $203/240\le x\le277/240$ and $83/120\le2x-1\le157/120$. The second bound is for the updated store variable.

The proof establishes the box result by a separate polynomial argument. It does not assert convergence of a particular solver, global uniqueness outside the box, or a physical interaction.
