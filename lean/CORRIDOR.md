# Attraction along the whole alternating branch

[ABCCorridor.attracting_corridor](TriOctagon/ABCCorridor.lean) proves local attraction at **every** \(0<\mu\le 1/200\) for the selected ABC parameters. The exchanged pair belongs to the family born at the flip and reached at the endpoint by the original Fourier launch. Starting close enough to **either** member of the pair, the even and odd subsequences converge to the corresponding two members with one common limiting rotation.

This is a new mathematical extension. The [published companion](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/main.tex#L465) leaves attraction in the middle unresolved. Its [terminal strip bound](STRIP.md) is sharper there. Its [128 continuation patches](ABCGRAPH.md) already enclose all the derivatives needed here, once the change of variables is taken into account.

## From the root equation to the native dynamics

Write \(Q\) for one step in quotient coordinates and \(H=JQ\) for that step followed by conjugate reflection. The exchanged point is fixed by \(H\), and \(H^2=Q^2\). Fix \(\mu>0\). Let \(s_i\) be the existing coordinate radii, \(x\) the normalized root, \((X_0,X_1,X_2,y,\nu)_i=s_i x_i\), \(t=\mu/\nu\), \(e=(q_1,q_2)\), \(p=(-q_2,q_1)\). The [chart](TriOctagon/ABCChart.lean) is

\[
 Z(x)=(tX,\sqrt{t}(e+t y p)).
\]

The divided residual \(R\) and the reflected update satisfy

\[
 H(Z(x))-Z(x)=\operatorname{diag}(t,t,t,-t^{3/2},-t^{3/2})R(x).
\]

At a zero of \(R\), differentiating the diagonal factor contributes zero. Write \(C=DZ(x)\) and \(D=D_xR\). [ABCDynamicBasis](TriOctagon/ABCDynamicBasis.lean) proves \(C\) invertible and [ABCDynamic](TriOctagon/ABCDynamic.lean) proves

\[
 C^{-1}DH(Z(x))C=I+BD.
\]

For \(w=(w_R,w_I)\), the [correction](TriOctagon/ABCDynamicFrame.lean) is
\[
 (Bw)_i=\begin{cases}
 (w_i+2tX_i(e\cdot w_I))/s_i & i<3,\\
 (-p\cdot w_I+3ty(e\cdot w_I))/s_3 & i=3,\\
 2\mu(e\cdot w_I)/s_4 & i=4.
 \end{cases}
\]
This identity is what makes the residual estimates usable here. A contracting solver for the root equation alone would give no dynamical conclusion.

## How the first interval stays strict

Use the weighted maximum norm with widths \(w=(15,15,12,16,10)\). These analysis weights were found by a numerical search and verified with integer interval arithmetic. They do not change the native map.

In the last row alone, replace the **explicit multiplier** \(\mu\) by \(1/100\), keeping \(D\), the root and all other terms at the original parameter. Call the comparison matrix \(G\). [ABCMetric](TriOctagon/ABCMetric.lean) encloses each entry. [ABCMetricScan](TriOctagon/ABCMetricScan.lean) checks all \(128\times5\) weighted row bounds
\[
 \sum_j |G_{ij}|w_j \le \frac{1999}{2000}w_i.
\]
The actual last row is \((1-100\mu)I_{4,*}+100\mu G_{4,*}\). Here \(0<100\mu\le1/2\). [ABCMetricRows](TriOctagon/ABCMetricRows.lean) therefore bounds its weighted sum by \((1-\mu/20)w_4\). The other four rows obey the same bound. Keeping this multiplier symbolic avoids losing strictness when the first closed interval includes zero.

[ABCMetricRate](TriOctagon/ABCMetricRate.lean) transfers the estimate to the derivative at the actual fixed point, in coordinates \(C\,\operatorname{diag}(w)\). [ABCBoth](TriOctagon/ABCBoth.lean) bounds the quotient two-step derivative by \((1-\mu/20)^2\). [ABCMetricLift](TriOctagon/ABCMetricLift.lean) obtains a local two-step factor \((1-\mu/40)^2\) and sums the phase increments. Continuity of the live next step transfers the conclusion to the other parity.

## Scope and verification

The chart is used at positive \(\mu\). The bound tends to one at onset and the neighborhood may depend on the parameter. No uniform basin size, global convergence, or Fourier entrance for an interior parameter is inferred. The [original onset result](ATTRACTION.md) gives the leading multiplier asymptotics.

Build the complete proof with `lake build TriOctagon.ABCCorridor`. The analytical weights are constants in the proof. Reproduction requires no optimizer or additional certificate.
