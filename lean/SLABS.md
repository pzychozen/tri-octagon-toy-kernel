# Integrable incoming signals on a transport interval

**WT-03, partial proof.** [Evolution and augmented storage](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/06_evolution.tex#L11) · Run `lake build TriOctagon.SlabUnique`.

With minimum delay at least \(h>0\), an incoming time \(t-\theta\) on slab \(n\) never exceeds \(nh\). The following proofs concern the forced subsystem **after** its incoming signal is known. They use energy coordinates in the moving frame. Write \(u(t)=x+\int_0^t g(s)\,ds\) with \(g(t)=F(t,u(t))+p(t)\).

1. [Slab](TriOctagon/Slab.lean) proves absolute continuity of this Hilbert-space path from Bochner integrability. Its exact work identity is
   \[
   \|u(t)\|^2-\|x\|^2=\int_0^t 2\langle u(s),g(s)\rangle\,ds.
   \]
   A pointwise incoming power bound almost everywhere therefore gives a finite energy budget.
2. [Forced](TriOctagon/Forced.lean) integrates the given input first and solves for the remainder by Picard–Lindelöf. The input can be extended by zero outside the slab. The field must be jointly continuous, bounded and Lipschitz in state uniformly on each bounded ball.
3. [SlabExistence](TriOctagon/SlabExistence.lean) proves the truncated solution cannot reach the cutoff radius if \(2\langle y,F(t,y)+p(t)\rangle\le j(t)\) for every state at almost every time, with nonnegative integrable \(j\). This gives existence for the entire slab and a bound at every time without assuming global conservation.
4. [SlabUnique](TriOctagon/SlabUnique.lean) cancels the common rough input in the difference of two paths, proves uniqueness by Grönwall and sums matched work at slab endpoints.

The remaining proof must construct the characteristic boundary histories on the specified geometry, carry the initial line profiles and receiver through those histories, and show that their work matches the subsystem at each step. The abstract forced evolution alone cannot establish that connection.
