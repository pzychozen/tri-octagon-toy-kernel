# Why 3B obstructs autonomous fractional steps

**The period-three return forces a gap.** There is a neighborhood of the 3B state $x$ which excludes $g(x)$ for **every** exact common-phase-equivariant root $g^m=F$, independent of the order $m$. Even discontinuous roots satisfy this exclusion. Therefore an autonomous equivariant semigroup with time-one map $F$ cannot be right-continuous at time zero on this one state. This conclusion uses the interval certificate for the relative return. It requires neither a stability test nor a choice of how to draw one tick.

## Which return is certified?

Use the native M3 map at $\mu=1/200$ with the original three labelled wells. Write $R_b z=bz$ for $|b|=1$, $c=e^{i\alpha}$ and $E=\{R_bx:|b|=1\}$. The [earlier verifier](../native/certify.py) isolates the second period-three seed, 3B, in seven real coordinates. Its exact equations are
$$
F^3x=R_c x,\qquad \operatorname{Im}x_0=0.
$$
The [record](../native/validation.log) gives $\alpha$ near $2.129220319192645$. Rounded coordinates and the rounded angle never enter the proof.

* In the verifier's `isolate` routine the residual $G$ consists of six real coordinates of the return difference and the slice equation. In a cube of radius $r=2^{-180}$ about the refined center $v$, the interval bounds give $\|I-C DG\|_\infty<2^{-100}$ and $\|CG(v)\|_\infty<2^{-300}$. Thus $w\mapsto w-CG(w)$ contracts into the interior. The first bound makes $C DG$ invertible and hence also the square matrix $C$. Its unique fixed point solves $G=0$ in the interior.
* The positive first real coordinate selects the slice. The update checks every prestage component for nonvanishing throughout the three steps. The modulus comparison separates $F x$ from the entire orbit $E$. These are the remaining hypotheses of `certified_no_flow`.
* An [independent interval test](../source/cross/verify_cross.py) eliminates the twist. With $v=F^3x$ and $x_0>0$ real, its five scalar equations are $|v_0|^2=x_0^2$ and $x_0 v_j=v_0 x_j$ for $j=1,2$. Accordingly $c=v_0/x_0$ is a unit rotation. Its [second record](../arb/results.jsonl) also certifies local uniqueness in a five-coordinate cube of radius $2^{-27}$. That radius uses the verifier's slice and center. It does not give the radius of the root exclusion in laboratory coordinates.

## What Lean proves

[NoFlow.lean](../../lean/modules/NoFlow.lean) contains 23 named theorems in `TriOctagon.NoFlow`. The mathematical implications hold for any positive return order with the stated hypotheses. The Arb interval inequalities and their correspondence to the selected parameters are external numerical premises.

1. **Isolation modulo phase.** Fixing the exact $\alpha$ in the seven-coordinate uniqueness box gives isolation on the slice. The map $y\mapsto R_{\overline{y_0}/|y_0|}y$ is continuous near every point of $E$ and sends that orbit to $x$. Nonzero prestages imply local equivariance for all three steps. Hence every sufficiently close return with the same twist lies in $E$ (`orbit_isolated`). No equivariance at a vanishing prestage is assumed.
2. **Even a varying twist is isolated.** In a neighborhood of $x$, the candidate twist is $b(y)=(F^3y)_0/y_0$. For a relative return its modulus is one. The local angle $\alpha+\arg(b(y)/c)$ is continuous at $x$, since the argument is taken near 1. The angle and the sliced state lie in the joint box. Uniqueness then gives $y\in E$ (`variable_twist_isolated`).
3. **Quotient.** For a phase quotient with an open projection at $x$, collapsing $E$, where nearby fixed points of the third iterate lift to relative returns, `quotient_isolated` transfers the preceding isolation. The ordinary circle projection is open since saturating an open set takes a union of rotations. On a regular phase-invariant domain where the induced map is defined, the class of $x$ is fixed by its third iterate and moved by its first. A continuous path of maps commuting with the induced map would move that class through its third-iterate fixed points. In a $T_1$ space an isolated such point is both open and closed in this fixed set. Connectedness forbids departure (`no_quotient_path`). Only the trajectory of that class has to be continuous.
4. **Laboratory coordinates.** If each $H_t$ commutes with $F$ and satisfies $H_t(R_cx)=R_cH_t(x)$, then $F^3H_t(x)=R_c H_t(x)$. The compact orbit $E$ is relatively open and closed among returns of this twist. A continuous trajectory from $x$ to $Fx$ is impossible (`no_lab_path`). Equivariance at this single twist and point suffices here.
5. **Roots and semigroups.** For $g^m=F$, commutation is automatic. If $g$ respects all rotations of $x$, near enough to $x$ its image must lie in $E$ by step 1. Then every iterate stays in $E$, contradicting $F x\notin E$ (`no_small_roots`). The neighborhood used here depends only on the original return. For an autonomous semigroup $H_{s+t}=H_s\circ H_t$ at nonnegative times, $H_0=\mathrm{id}$, $H_1=F$, the maps $H_{1/m}$ are exactly such roots. Right-continuity at zero on $x$ would bring their values into the excluded neighborhood (`certified_no_flow`).

This rules out the specified autonomous embeddings. Separate roots far from the identity, explicit time dependence, hidden state, and interpolations of recorded endpoints are separate questions. Neither winding parity nor a preferred sub-tick trajectory follows from this obstruction.

From this package's root in Command Prompt, activate the `torment` conda environment and run `python -B ../lean/verify.py` against the pinned kernel. The full package check also audits theorem dependencies.
