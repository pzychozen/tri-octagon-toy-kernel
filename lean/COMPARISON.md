# What a common phase can conceal

[HISTORY-01, §§4–7.1](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/KERNEL_HISTORY_AND_COMPARISON/source/KERNEL_HISTORY_AND_COMPARISON_v0.1.md#L87) gives two comparisons. Matching the well coefficients tests whether two implementations agree on a finite population. Replacing the historical wells by L01 tests how tuning changes the trajectory. The proofs below use exact real and complex arithmetic in `TriOctagon.Comparison`.

## What changes first

[ComparisonTuning](TriOctagon/ComparisonTuning.lean) proves the conditional harmonic selection in §4. If a pair term must tolerate a third turn of one endpoint at every angle, its integer frequency must be divisible by three. This holds separately for cosine and sine. The gradient of (6) gives the native kick at $\lambda=3\eta A$. The derivative is with respect to one phase at fixed other phases. The independent shift assumption is extra. On an isolated input, even the first graph step exposes this change to an empty neighbour when $g\ne0$.

Equation (12) gives a precise test for when two pre-phase vectors match. Each occupied input site must have the same well coefficient. [ComparisonDelay](TriOctagon/ComparisonDelay.lean) works this through two updates for seed $(1,0,0)$ with nonnegative wells and first coefficient one. The first state is $(0.6,0.2,0.2)$ for both profiles. At update two, using the paper's one-based indexing,

$$d_U^2 = \frac{(k_2-1)^2+(k_3-1)^2}{10000}.$$

This applies to scaled and soft. Simple has first coefficient 0.7.

## What registration removes

[ComparisonDistance](TriOctagon/ComparisonDistance.lean) proves the minimum in (14) with the Euclidean norm of six real coordinates. Write $z=\sum_j\overline{x_j}y_j$ and $c_*=\exp(i\arg z)$. The cost at any unit complex number $c$ is

$$\|cx-y\|_2^2 = \|x\|_2^2+\|y\|_2^2-2|z| + |z|\,|c-c_*|^2.$$

Every phase minimizes the cost if $z=0$. Otherwise the optimal rotor is unique. The minimum is zero exactly when the two raw matrices $xx^*$ and $yy^*$ coincide, including zero states.

[ComparisonTerminal](TriOctagon/ComparisonTerminal.lean) gives strict lower bounds on $d_U$ from just the displayed terminal magnitudes of `gate_seed`, allowing half a unit of rounding in the sixth decimal place for every magnitude. Arbitrary phases are allowed.

| Profile versus L01 | Proved lower bound | Reported aligned distance |
|---|---:|---:|
| Scaled | 1.347407 | 1.347409 |
| Soft | 0.445634 | 0.445636 |
| Simple | 0.030474 | 0.030475 |

Conversely the [opposite-phase construction](TriOctagon/HistoryContrast.lean) has $d_U=0$ at every update, yet after $n$ updates the auxiliary memory separation is at least $2(1-0.99^n)/9$. Its two drives differ. Once the drives agree, even if they vary over time, the previous difference scales by $0.99^n$. The first integer update at or below half is 69.

## Checking the finite evidence

[ComparisonCensus](TriOctagon/ComparisonCensus.lean) proves that under the single-stop policy, nine memory refusals and 9,207 subsequent missing samples over 1,024 updates force every refusal to occur at update one. EMA already lacks a value on the refusal tick, for 9,216 unavailable entries. Counts of refusals remain separate from counts of unavailable samples.

[ComparisonIntervals](TriOctagon/ComparisonIntervals.lean) proves the polynomial tests for distance intervals and the small-increment threshold used by [the optional checker](check_comparison.py). From this directory in Command Prompt, replace the two paths with local directories. Only the last command needs the original P3 packet.

```bat
lake build TriOctagon.ComparisonCensus TriOctagon.ComparisonDelay TriOctagon.ComparisonIntervals TriOctagon.ComparisonTerminal
conda activate torment
python -B check_comparison.py "PATH_TO_PINNED_PHYSICS_TREE"
python -B check_comparison.py "PATH_TO_PINNED_PHYSICS_TREE" --p3 "PATH_TO_LOCAL_P3"
```

The first Python command checks the paper, identity list and figure excerpt at the linked revision, normalizing CRLF to LF before SHA-256 comparison. It checks the counts, printed numbers and consistency of the plotted series. The second also checks 23 pinned member digests, follows the two trajectory indices, and compares one-step and constructor records bound separately by the local manifest. No packet code is run. The packet and its data are not included.

The local comparison passed 75 successful first steps, three joint overflow refusals, 16 constructor history mappings, and 76,875 sample pairs from 75 matched trajectories. All 25 additional L01 trajectories were checked for finite states and clocks. The comparison uses exact hexadecimal tokens for raw and pre-phase states, repeated clock addition and successful observer values. It compares refusal statuses without requiring identical exception text.

For all 3,075 historical versus L01 gate comparisons the checker converted the stored binary64 coordinates into exact rational numbers. Both distances fell within $10^{-12}$ of their plotted values. The four sets of terminal magnitudes satisfy the rounding premises above. The first windows of 32 small increments ended at updates 126, 216 and 315 for scaled, soft and simple respectively.

**Rounding qualification for §7.** The largest separation at update 1,024 among the three isolated-channel starts is exactly $2^{-52}$ for scaled and zero for the other three configurations. The printed $2.22\times10^{-16}$ is a rounded description. A literal upper bound needs $2^{-52}$ or, for example, $2.23\times10^{-16}$.

The record checks are executable evidence outside Lean. They do not certify the parser, archived binaries, execution provenance, a universal floating-point identity, asymptotic convergence or production equivalence. HISTORY-01 remains partial.
