# Clock memory, route choice and the three-ring focus

## Four symbols in existing coordinates

[MemoryBranches](TriOctagon/MemoryBranches.lean) uses the [portal counter](../notebook/TriOcta_Lab/web/portal-math.js) and [panel reader](../notebook/TriOcta_Lab/web/portal-panel.js). A counter value $c$ has twelve positions. Its contribution to the cosine drive depends on $c\bmod 4$. Moving the counter ahead by four leaves the drive unchanged and increments its residue modulo three. A trit is a digit with three possible values.

| Trit | Coordinate |
| --- | --- |
| First lesson | $(c_6-c_3)\bmod 3$ |
| Second lesson | $(c_2-c_3)\bmod 3$ |
| Tendency | $(c_4-c_1)\bmod 3$, shifted by one when interpreted as a signed tendency |
| Last observation | Strict winner of the three powers comparing face sums 3 and 1 |

The positions $c,c+4,c+8$ modulo twelve give the three choices per counter trit. Rotating faces 2, 3 and 6 together by a panel step moves the fourth symbol and preserves their internal cross products. The designated tie **symbol** is itself stored with a unique winning panel. A physical tie between the largest measured powers fails the strict reader.

The proofs exhibit all 81 words, prove uniqueness, and cover every ordered replacement. A counter pair preserves its trit exactly when elapsed tick counts agree modulo three. A common unit rotation on the two sums preserves the panel vote. These are conditions on the readout. Drift from independent evolution, near ties, noise, and the numerical protection and undo protocols require separate tests.

## When to keep the shared favorite

[ContactSelection](TriOctagon/ContactSelection.lean) derives the directional contact gains from the [existing panel weights](TriOctagon/Panel.lean). Write $L>0$ for harmonic amplitude and $a,b,f$ for the three demand shares. Avoiding A gains $L(1-3a)/2$ over uniform timing and $L(3b-1)/2$ over favoring F.

In the reflected 50/45/5 pair, a forecast $q$ assigns B the share $(1+8q)/20$. A directed lesson beats the common favorite only above $17/24$ for A or below $7/24$ for B. An interval forecast must clear the relevant threshold at its nearest endpoint to guarantee a strict gain. When the conditional forecast is exactly $1/2$, either lesson costs $L/8$ in expected contact. Randomizing between those two choices leaves the loss unchanged. This compares continuous contact for three specified actions. No bound on decoded signs or evidence that the forecast is calibrated follows.

## The native graph and a separate field model

[BalancedShare](TriOctagon/BalancedShare.lean) checks the [focus readout](../notebook/TriOcta_Lab/FOCUS_RUN.md). For complex samples $x_i$ of positive total energy, set $C=|\sum_i x_i|^2$ and $D=\sum_{i<j}|x_i-x_j|^2$. The common share is $C/(C+D)$ and equals $\mathrm{alignment}^2/(1+2\,\mathrm{imbalance}^2)$. The isolated [graph update](TriOctagon/Graph.lean) preserves $C$ and multiplies $D$ by $(1-3g)^2$ per tick. If both components are present, the share rises precisely for $0<g<2/3$. At $2/3$ the graph preserves it. Nonlinear and phase terms are outside this statement.

[OpposedDrive](TriOctagon/OpposedDrive.lean) considers two fixed field templates $A,B$ with linear weights $1+x,1-x$. The product $1-x^2$ determines the magnitude of the bias and loses its sign. The imbalance $2x$ retains it. The squared deviation from $A+B$ is $x^2\lVert A-B\rVert^2$. This uses a linear superposition assumption.

[FocusBand](TriOctagon/FocusBand.lean) takes the [three-ring model's central force and curvatures](../notebook/TriOcta_Lab/FOCUS_FIELD.md) as inputs. Assume $H>0$ and $r^2>b^2$. The origin requires equal end weights. A positive waist strength with both curvatures positive exists exactly when

$$
R^2+a^2<3H^2,\qquad (H^2-a^2)r^2>(2H^2-R^2)b^2.
$$

Equalizing the curvatures uniquely maximizes the smaller one over real strengths. The equalizing strength is positive exactly for $R^2<2H^2$. [FocusScaling](TriOctagon/FocusScaling.lean) proves that scaling both waist radii by $k>0$ and the strength by $k^4$ preserves both central curvatures. Halving the waist dimensions divides the required strength by sixteen. Exact rational bounds enclose the default strength thresholds and the equalizing strength. The test is local. It does not determine basin size, geometric fit, or a physical pressure law.

## Can 35 sites project to one midpoint?

[Midplane](TriOctagon/Midplane.lean) uses the [welded shell coordinates](TriOctagon/Shell.lean). For two distinct endpoints, the axis midpoint condition is equivalent to equal squared distances from the endpoints. Neither endpoint qualifies.

A line cuts a panel's circumcircle at most twice. The proof fixes the coordinate normal to that line, so the square of the remaining coordinate is fixed. This leaves at most two signs. Consequently a transverse plane meets at most six vertices per shell. If the plane coincides with a panel, the two hits on each neighboring panel are already shared welds. Only the eight labels of the coincident panel remain.

The theorem `all_rotations` expresses the cutting normal separately in the local frame of each concentric shell. Both normals can be arbitrary unit vectors. For an inner scale $0<k<1$ the two panel distances differ, so at most one shell can contribute eight. A central cut has at most $6+6+1=13$ marked sites. Any cut has at most 14. This excludes the proposed 35-site equality and leaves attainability of 14, near coincidences and smaller subsets open.

## Can the surprise counter wrap too early?

[PredictiveDoubt](TriOctagon/PredictiveDoubt.lean) formalizes the exact-real version of the [NGI 16 confidence rule](../experiments/NGI_15_20261226/prediction/selector.mjs). Count informative comparisons only. A neutral observation holds both registers. If $y=\pm1$ contradicts $x$ strongly enough that $xy<-1/5$, then $x'=(7x+y)/8$ and $1+|x'|=(1+|x|)7/8$.

After four consecutive surprises starting in $[-1,1]$, confidence has magnitude at most $353/2048$, approximately 0.17236. This bound is reached by starting at 1 and taking four negative observations. The counter returns to zero at four, but confidence alone then keeps the selector paused at the 0.32 cutoff. A fifth consecutive surprise is impossible. This concerns successive informative updates under the stated rule, with no phase errors. It gives no guarantee about how often the rule helps.

The final theorem isolates the [censored-request control](../experiments/NGI_15_20261226/prediction/README.md). With the same initial state, observation tape and random draws, a deterministic selector has one next action. If two worlds require different actions it cannot be correct in both. The simulation supplies the matching histories. The theorem is conditional on their equality.
