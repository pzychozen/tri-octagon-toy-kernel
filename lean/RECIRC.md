# Recirculation and diversion accounting

[Recirc.lean](TriOctagon/Recirc.lean) · [Source assumptions](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIRCULATION_AND_DIVERSION_ACCOUNTING/publication/v0.1/manuscript/foundations.tex) · [Return and throughput](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIRCULATION_AND_DIVERSION_ACCOUNTING/publication/v0.1/manuscript/return.tex#L22) · [Diversion ledger](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/RECIRCULATION_AND_DIVERSION_ACCOUNTING/publication/v0.1/manuscript/diversion.tex#L45)

Run `lake build TriOctagon.Recirc` from `lean`. The namespace is `TriOctagon.Recirc`.

### RECIRC-01 · Characteristic return

`Loop` takes two periodic real profiles, circumference $L>0$ and speed $c>0$. Time is measured from the start of an entirely source-off interval. The supplied characteristic formula gives $w_+(s,t)=w_+(s-ct,0)$ and $w_-(s,t)=w_-(s+ct,0)$. All circuit claims require this formula throughout the window.

`Loop.recur` and `Loop.fields_recur` establish return of both profiles and the reconstructed $(p,r_c)$ after $L/c$. This period need not be minimal. `shifted_stock` and `Loop.stocks` prove conservation of each $\int_0^L w_\pm^2/2$ under any translation. `Loop.depletion` rules out positive proportional depletion when total storage is positive.

The translation identities hold for periodic representatives. A finite stock interpretation requires square integrability over a period. The proof starts from the supplied profiles and leaves the PDE well-posedness and Sobolev representative theorems to the source.

### RECIRC-02 · A fixed cut

`Loop.cut_plus` and `Loop.cut_minus` change variables in the two interval integrals, reversing the limits on the forward-moving profile. For the paper's point-cut interpretation, `Loop.throughput` and `Loop.field_throughput` use continuous representatives. They prove

$$
\int_t^{t+L/c} ce(s_*,u)\,du=E(t),\qquad
\int_t^{t+L/c} cp(s_*,u)r_c(s_*,u)\,du=E_+(t)-E_-(t).
$$

`Loop.energy_eq` and `Loop.current_eq` check the change of variables from the two characteristic fields. `Loop.repeated` gives gross throughput $mE(t)$ over $m$ whole circuits. A cut can count the same storage repeatedly.

### RECIRC-03 · What a deficit can identify

`balance` specializes the route ledger to zero other boundary transfers, retaining signed work and inventory. `return_ratio` gives the work and inventory correction. With zero work, launch $Q>0$ and return $(1-d)Q$ for $0<d<1$, `two_ledgers` proves two compatible accounts with distinct diverted fractions $d$ and $0$. In fact `deficit_split` admits every $f\in[0,d]$, with diversion $fQ$ and inventory increase $(d-f)Q$. These are accounting witnesses. No receiver, native feedback, actual leak or physical efficiency is inferred.
