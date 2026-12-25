# Two-sided exchange in the energy norm

[RX, global exchange evolution](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIPROCAL_CHIRAL_EXCHANGE/publication/v0.1/manuscript/wellposed.tex#L4) · **Partial coverage** · Run `lake build TriOctagon.SkewPort`.

Use the weighted real Hilbert norm with \(\|x\|^2=2H_{\rm tot}(x)\). Let \(S(t)\) be a jointly continuous linear isometric group. For a continuous feedback \(B\) bounded and Lipschitz on every bounded ball, with \(\langle x,B(x)\rangle=0\), [Mild](TriOctagon/Mild.lean) proves that every initial state has a unique continuous trajectory on all of \(\mathbb R\) satisfying

\[
v(t)=S(t)x+\int_0^t S(t-s)B(v(s))\,ds.
\]

Its norm is constant. The proof only differentiates \(S(-t)v(t)\), so it requires no differentiability of the original state under free translation.

* [EnergyFlow](TriOctagon/EnergyFlow.lean) proves a uniform Lipschitz bound for radial truncation. Truncating the input to the feedback preserves the zero-work equation.
* [GlobalEnergy](TriOctagon/GlobalEnergy.lean) applies Picard–Lindelöf on each finite interval to the truncated equation. Conservation keeps the solution inside the original ball and removes the truncation. Uniqueness makes the interval solutions agree on overlaps.
* [SkewPort](TriOctagon/SkewPort.lean) proves the estimates directly for bounded linear and bilinear feedback \(B(x)=Ax+D(x,x)\) with each contribution doing zero total work. It also checks the scalar port cancellation when \(J(x)x=2f(x)\) and proves forward continuous dependence with the bound \(e^{Kt}\) on each energy ball.

What remains for the concrete RX claim is to construct the periodic translation action on the specified function space, instantiate the two port maps with the actual tent profiles and weighted adjoints, and justify the stronger spatial regularity conclusions. No change to the native recurrence or additional physical carrier law follows from this proof.
