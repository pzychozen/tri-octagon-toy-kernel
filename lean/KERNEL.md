# From the face graph to the native step

The scientific recurrence follows [Paper A, §§2–6](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_A/publication/paper_A_publication.md) and [the frozen dynamics](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/dynamics.py). Compare the [Lab's historical TORMENT step](../notebook/TriOcta_Lab/kernel_torment/core.py#L46-L64) and [its turning experiment](../notebook/045_Science_Atlas/PAPERS.md#turning-and-capture). All indices below are cyclic. Predecessor and successor count separately, even if they coincide.

## What gets updated

[Native.lean](TriOctagon/Native.lean) stores one complex coefficient per site. In the triad the slots are A, B, C in order. First compute the entire vector $v$ from $x$.

$$
Lx_i=x_{i-1}+x_{i+1}-2x_i,\qquad
v_i=x_i+\epsilon x_i(k_i-|x_i|^2)+g Lx_i .
$$

With $\theta_i=\arg_0(v_i)$ and $\arg_0(0)=0$, compute both neighbors from that same vector.

$$
d_i=\lambda\sum_{\sigma\in\{-1,1\}}\sin\big(3(\theta_{i+\sigma}-\theta_i)\big),
\qquad x'_i=v_i e^{i d_i}.
$$

- `turn_eq_polar` proves equality with the polar version, including at zero. `norm_step` and `zero_iff` isolate exactly what the phase step preserves.
- `kick_zero_sum` uses antisymmetry for each undirected edge. Consequently `sync_product` gives $x'_0x'_1x'_2=v_0v_1v_2$. This is the **complex product**, including its phase whenever nonzero. The prestage may change the product. Total intensity has a separate [exact budget](READOUTS.md).
- `extended` permits a supplied additive offset before synchronization and a supplied sample afterward. `deterministic_specialization` sets both to zero. Exact arithmetic permits regrouping additions. The Python implementation has a specific rounding order, a random generator and a separate display clock. NumPy signed zeros can also affect the returned angle. The proofs check the equations with the stated zero convention. Equivalence of compiled code would require further work.

## The half-turn and its limits

[Graph.lean](TriOctagon/Graph.lean) works on three sites. Put $m=(x_0+x_1+x_2)/3$. Lean proves $Lx_i=-3(x_i-m)$, preservation of $m$, and for every nonnegative integer $t$,

$$
((I+gL)^t x)_i=m+(1-3g)^t(x_i-m).
$$

The real and imaginary triples have the same balanced axis $(1,1,1)/\sqrt{3}$. At $g=2/3$ each rotates by a half-turn about that axis. At $g=0.6668$ the transverse multiplier is exactly $-2501/2500$. [Research 039](../notebook/039_Exchange_and_Half_Turn/) motivates the comparison.

The full recurrence only specializes to this isolated graph when the other terms vanish. `nonlinear_witness` starts at the constant state 2 with wells 1, $\epsilon=1$, $\lambda=0$ and $g=2/3$. Two updates give $2\to-4\to56$. This rules out a general two-step identity. Explaining a specific historical alternating run requires its actual coefficients and state.

## Zero, rotation and the half-ring

[Symmetry.lean](TriOctagon/Symmetry.lean) proves common unit rephasing for every nonzero prestage chart. The hypothesis is on **v**, even for a nonzero input. At $(0,1,1)$ with $g=\epsilon=0$ and $\lambda=\pi$, multiplying by $i$ before the step gives $-i$ at site 1. Multiplying by $i$ afterward gives $i$. This is the mechanized exception to unrestricted rotation covariance.

Conjugation does respect the zero convention. If the wells repeat across shift $s$ and $x_{i+s}=\bar x_i$, the relation survives every iterate. On twelve sites with $s=6$ the alternating coefficient of the **imaginary part** vanishes by exact cancellation. This still permits an alternating real part. See [Cycle cover](../notebook/045_Science_Atlas/COVER.md) for the observed trajectories and [Coherence](COHERENCE.md) for the separate regular-block result.

## Lifting to more sites

[Cover.lean](TriOctagon/Cover.lean) defines $P$ by reducing canonical representatives. The [cycle packet](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_02_cycle_covering/) records the distinction between these statements.

| Question | Checked result |
| --- | --- |
| Does $\Delta_n P=P\Delta_d$ hold for every input? | Exactly when $d$ divides $n$ for positive sizes. |
| Is the image invariant under $\Delta_n$? | Exactly when $n<d$, $d$ divides $n$, or $(n,d)=(3,2)$. In the exception, applying the two-site Laplacian counts a neighbor twice. |
| Does the deterministic nonlinear step commute with repetition? | Yes for $d\mid n$ and pulled-back wells, for any finite number of updates. Zeros are allowed. |
| Can $P/2$ replace $P$ on the 3-to-12 lift? | It preserves squared norm and intertwines the Laplacian. A constant input of 2 with wells 4, $\epsilon=1$, $g=1/5$, $\lambda=0$ disproves the nonlinear identity. |

The [Fourier proof](SHELL.md) identifies the three-periodic sector and its complement. Nothing here establishes attraction to that sector.

## A sharp invariant domain

[Bound.lean](TriOctagon/Bound.lean) follows [Atlas 09](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/mathematical_atlas/entry_09_bounded_operating_region/TRIOCTAGON_ATLAS_09_BOUNDED_OPERATING_REGION_SOURCE_PACKET_v0.1.md). Take $\epsilon=1/20$, $g=1/5$, $0\le k_i\le8$, and $|x_i|\le3$. The central coefficient $(12+k_i-|x_i|^2)/20$ is nonnegative. Each neighbor contributes at most $3/5$. Writing $r=|x_i|$ and $u=2\sqrt{15}/3$ gives

$$
B-\left((1-r^2/20)r+6/5\right)=\frac{(r-u)^2(r+2u)}{20},
\qquad B=6/5+4\sqrt{15}/9<3.
$$

The phase strength is any real number. Every updated modulus is at most $B$ and the original domain is invariant by induction. On the triad the real input $(u,3,3)$ with all wells 8 attains $B$ at site zero. This establishes sharpness for that uniform domain. It gives neither an attraction rate nor a floating-point safety guarantee.
