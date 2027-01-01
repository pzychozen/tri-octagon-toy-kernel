# Where did the offset $1/200$ come from?

**The oldest trace I located is an entrance experiment.** It used three offsets, including $0.005$. Paper G later certified the launch at exactly that offset. Its coefficients also admit the identities $1/12$, $3/50$ and $1/200$ below. I found no record that those identities motivated the experiment. They offer a way to compare the constructions today.

## From an experiment to a certified endpoint

All Paper G references below use the [Paper G source tree](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1). Paths beginning with `authorities/`, `inputs/`, `results/` or `verifiers/` are relative to `papers/PAPER_G/v0.1.1/reproducibility/`. The paper itself is `papers/PAPER_G/v0.1.1/source/paper_g.tex`.

* **1 October 2026.** The original, partly superseded M2 derivation reports 30,000 updates at 30 digits with the prescribed Fourier input and no added perturbation. The offsets were $0.005,0.02,0.05$. The smallest was also tested with the conjugate input. Both $0.005$ and $0.02$ gave very close numerical agreement with the corresponding host-seeded cycles. There was no host comparison at $0.05$. These are historical numerical observations. See `authorities/M2_ORIGINAL_DERIVATION_SUPERSEDED_IN_PART.md` lines 1–5, 150–163 and 177.
* **2 October.** The corrected M2 result gives a local branch for sufficiently small positive $\mu$, with second-iterate multiplier $1-4\sigma\mu+O(\mu^2)$. It leaves the interval unspecified. A *separate* numerical onset study sampled $0.0001,0.0004,0.0016$. See `authorities/M2_JOINT_ACCEPTANCE.md` lines 148–171 and `paper_g.tex` lines 276–282.
* **4 October.** M3 specifies $\epsilon=1/20,\ g=1/5,\ k=(1,1.2208964704604097,6.35310346037241)$ and $\lambda=\lambda_c+1/200$, with exact decimal entries in $k$. The host determines $\lambda_c=(1+1/m_1)/9$. The Fourier input $(1,-1/2-i\sqrt3/2,-1/2+i\sqrt3/2)$ has squared norm 3. Its quotient is inside $U_+$ at index 301. The two-step contraction bound is $0.9578$, and the certified orbit has period two. See `authorities/M3_JOINT_ACCEPTANCE.md` lines 25–58, `inputs/m3_nominal_seed.json` lines 8–17, `verifiers/m3_nominal_crosscheck_v0_2.py` line 19 and `verifiers/m3_claude_review_v0_2.py` lines 57–58. The last check uses an exact fraction. `authorities/M3_CODEX_RECONCILIATION.md` lines 170–176 distinguish an earlier symmetry check with incorrect normalization from the correctly normalized main propagation.
* **13 November.** The branch companion extends the connection from M2 to M3 over $0<\mu\le1/200$. Its 128 patches use endpoints $i/25600$ through $128/25600=1/200$. The choice of $1/200$ predates this subdivision. See `trioctagon-physics` at `46bf108`, `papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/main.tex` lines 76–81, 343–348 and 365–370. See also `tri-octagon-toy-kernel` at `ee879ec`, `lean/CORRIDOR.md` line 3 and `lean/TriOctagon/ABCCorridor.lean` lines 37–43. Local attraction along a branch and capture of a prescribed launch are distinct claims. [The endpoint investigation](Endpoint.md) extends the former a little beyond $1/200$.

These records document a tested value and a later theorem. The motivation for including that decimal in the first experiment is undetermined. Here $\mu=\lambda-\lambda_c$ is a parameter offset with no declared energy unit.

## A coefficient calculation at the real host

Start with Paper G, lines 195–200 and 215–233. At fixed real host $u$, write $e=\epsilon$ and

$$
D=\operatorname{diag}(k_i-3u_i^2),\qquad
L=\mathbf 1\mathbf 1^T-3I,\qquad
P=I-\mathbf 1\mathbf 1^T/3,\qquad
J(e,g)=I+eD+gL.
$$

$J$ is the real block $J_R$ at the native coefficients. The new comparison uses the projection $P$ onto zero-sum contrasts. Paper G's gauge slice instead uses orthogonality to the host. The following variations hold the diagonal $D$ fixed. Re-solving the host at each coefficient would pose a different problem.

Since $LP=PL=-3P$, we have

$$
P(J-I)P=ePDP-3gP,\qquad
T(e,g):=PJ(e,g)^2P=(1-3g)^2P+2e(1-3g)PDP+e^2PD^2P .
$$

There is no intermediate projection between the two updates. The mixed difference isolates the interaction between $e$ and $g$,

$$
T(e,g)-T(e,0)-T(0,g)+T(0,0)=-6egPDP .
$$

At Paper G's coefficients, the full two-step coefficient of $PDP$ is $1/25$. The mixed coefficient is $-3/50$. Take the ratio of the one-step scalar magnitudes and the magnitude of the mixed scalar,

$$
H=\frac e{3g}=\frac1{12},\qquad M=6eg=\frac3{50},\qquad HM=2e^2=\frac1{200}.
$$

These are coefficients in a specified decomposition. The sign pair for a geometric mark comes from reflecting about the center. The formulas alone assign no two observed coordinates. In fact the product cancels $g$ for every nonzero $g$, and $\lambda$ is absent. Doubling $D$ and halving $e$ leaves the linear map unchanged yet gives $H=1/24,\ M=3/100,\ HM=1/800$. This tests a change of representation of the matrix only. The full nonlinear model fixes its own normalization.

[Host.lean](../lean/modules/Host.lean) proves the identities and the rescaling control in 16 named results, including the link to `FlipJet.radialMap` in the public kernel. See `lean/TriOctagon/FlipResult.lean` lines 42–43 and `lean/TriOctagon/FlipJet.lean` lines 23–24. [Bridge.lean](../lean/modules/Bridge.lean) studies a separate comparison based on the native input and intensity response.

## Testing all six historical trial offsets

Suppose $uv=K+1,\ 1\le u<v$, with closest factors required. Their paired absolute offsets are $K(K+u+v)/2$ and $K(v-u)/2$. Scaling the outer offset to $1/12$ puts the inner one at $\mu$ exactly when

$$
\frac{v-u}{K+u+v}=12\mu=\frac ab .
$$

With $a,b>0$, elimination gives

$$
(b-a-au)v=(b+a)u-a,\qquad
(b-a-au)(av+b+a)=b^2-2a^2.
$$

The first right-hand side is positive. Thus $1\le u\le\lfloor(b-a-1)/a\rfloor$. For each such $u$, retain integral $v>u$ and check whether $uv$ has a divisor $x$ with $u<x\le\lfloor\sqrt{uv}\rfloor$. Such a divisor gives a closer pair. This is finite for each ratio without a cutoff on $K$.

| Trial $\mu$ | $12\mu$ | All candidate pairs | Closer pairs in the same order |
|---|---|---|---|
| 0.0001 | 3/2500 | (821, 60440), (832, 2082493) | (6568, 7555), (40352, 42938) |
| 0.0004 | 3/625 | (205, 18391), (207, 129993) | (1735, 2173), (621, 43331) |
| 0.0016 | 12/625 | (51, 32475) | (1275, 1299) |
| **0.005** | **3/50** | **(10, 31)**, (15, 396) | **None for (10, 31)**, (66, 90) |
| 0.02 | 6/25 | (2, 8), (3, 87) | (4, 4), (9, 29) |
| 0.05 | 3/5 | None | — |

Only $(10,31)$ survives, giving $K=309$. [SRGFourMarks.lean](../lean/modules/SRGFourMarks.lean) proves the $1/200$ case for all eligible steps. The other rows are exact integer checks. This is a retrospective comparison under a chosen scaling. It cannot establish that M2 selected $\mu$ using these factors.
