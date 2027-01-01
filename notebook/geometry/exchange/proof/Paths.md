# How much can the three site clocks disagree?

**For the certified 3B return, changing only the progress along the three straight amplitude segments changes the origin exchange.** The sharp threshold for the spread of the three progress coordinates is
$$
d_* = 0.0366088723633972969044\ \pm 3.67\times10^{-23}.
$$
This is a dimensionless fraction of a local amplitude segment. Its physical duration is unspecified. Both trajectories below retain the same exact committed states, prestages, and continuous kick interpolation. Both have strictly increasing site clocks and respect endpoint reversal.

## Experiment

Use the [earlier independent verifier](../source/cross/verify_cross.py) to isolate relative period-three orbit B with its labelled wells $k_0<k_1<k_2$. For each tick freeze the initial state $z$, exact prestage $P$, and native kicks $\kappa_j$. Interpolate first by
$$
z_j(t)=z_j+\tau_j(t)(P_j-z_j),\qquad 0\le t\le1.
$$
Then use $P_j e^{it\kappa_j}$ over a fresh unit interval. The update at each tick is unchanged. The clocks apply to the already computed displacements. The coupling is never recomputed from a partly advanced state.

The baseline uses $\tau_j=t$. To vary one clock, let $S(x)$ be zero for $x\le0$, $3x^2-2x^3$ on $[0,1]$, and one for $x\ge1$. Define
$$
L(t)=S(18t)S(9-18t),\quad W(t)=L(t)-L(1-t),\quad
\tau(t)=(t-dW(t),t,t).
$$
The exceptional site is the one with the smallest well. This rule commutes with simultaneous relabelling of sites and wells, conjugation, and common rotation. It is a proposed observation convention. There is no derived physical delay at that well.

The clock functions are $C^1$. Their endpoint symmetry is $\tau_j(1-t)=1-\tau_j(t)$. This concerns interpolation of a fixed pair of endpoints. The native update itself need not be reversible. The transition pieces of $S$ have derivative at most $3/2$ and do not overlap in the products, so $|W'|\le27$. For $d=0.037$, every speed is at least $1/1000$. Also $|W|\le1$, with $W=1$ on $[1/18,4/9]$. Thus the maximum clock spread $\max_j\tau_j-\min_j\tau_j$ is exactly $d$ for $0\le d<1/27$. If the mean site progress must equal the time variable, reparametrize by the strictly increasing mean $\bar\tau=t-dW(t)/3$. This retains the same path, spread and reversal property.

## Interval results

Let $A,B$ be the two Fourier coefficients and $H$ the host anchor. In order, the four winding columns measure $A/H,B/H,\delta\bar H^2,A/B$, where $\delta=-2AB$. Odd discriminant winding exchanges the two optimal origins. The shape column is independent of common rotation.

| Amplitude path | $A/H$ | $B/H$ | Discriminant | Shape | Exchange |
|---|---:|---:|---:|---:|---|
| Simultaneous chords | 0 | 3 | 3 | −3 | Yes |
| Reversal-symmetric clocks, $d=0.036$ | 0 | 3 | 3 | −3 | Yes |
| Reversal-symmetric clocks, $d=0.037$ | 1 | 3 | 4 | −2 | No |
| Shortest phase arcs, linear radii | 0 | 3 | 3 | −3 | Yes |
| Shortest phase arcs, geometric radii | 0 | 3 | 3 | −3 | Yes |
| Well-rank clocks $(t^2,t,2t-t^2)$ | 3 | 3 | 6 | 0 | No |

The last row fixes the mean progress at $t$ but lacks the individual reversal symmetry. The polar controls use the principal angle of $P_j/z_j$, unambiguous here. The numerical check certifies every $\det(z_j,P_j)\ne0$, so no individual straight amplitude segment passes through zero either. The counts use interval subdivision and signed ray crossings, including the entire kick path. The principal-angle controls leave the class of straight site segments. The sharp spread bound below concerns the straight segments only.

## Sharpness for arbitrary continuous site clocks

Fix any one of the three complex linear functionals $A,B,H$ on a given tick. Its value during the amplitude interpolation is
$$
M(\tau)=a+\sum_j D_j\tau_j,\qquad
b=\sum_j D_j,\qquad \ell_j=[b,D_j],\quad [x,y]=\operatorname{Im}(\bar x y).
$$
Here $a=M(0)$ and $D_j$ is the effect of advancing site $j$ completely while the other sites stay at their starting values. If $M(\tau)=0$, taking the determinant with $b$ gives $\sum_j\ell_j\tau_j=[a,b]$. Since $\sum_j\ell_j=0$, subtracting the smallest clock value leaves this sum unchanged. Bounding positive and negative contributions separately gives
$$
\max_j\tau_j-\min_j\tau_j\ \ge\
\frac{|[a,b]|}{\sum_{\ell_j>0}\ell_j}.
$$

[All nine Arb bounds](../arb/clock_paths.log) have positive denominator. In approximate decimal form they are

| Tick, starting at zero | $A$ | $B$ | $H$ |
|---|---:|---:|---:|
| 0 | 0.038069 | 1.264651 | 0.049265 |
| 1 | **0.036609** | 0.951855 | 0.049428 |
| 2 | 0.051945 | 1.911465 | 0.071552 |

Any continuous clocks with fixed endpoints and spread below $d_*$ deform to the synchronous clocks by convex interpolation. The spread decreases to zero, so none of the three modes can vanish during the deformation. The kicks stay fixed. Homotopy invariance gives the same exchange as the baseline. At exactly the bound the same conclusion holds for a path on which the three modes never vanish, since every intermediate deformation toward synchrony has strictly smaller spread.

At tick 1, mode $A$, the signs of $\ell$ are $(+,-,-)$ and $[a,b]<0$. The equality configuration has the first site lagging both others. Substitution gives $M=a+bt-dD_0$. The **exact** pair
$$
t_*=-[a,D_0]/[b,D_0],\qquad d_*=-[a,b]/[b,D_0]
$$
solves the complex equation by the nonsingular two-dimensional linear system. Arb puts $t_*=0.441710622199024094866\ldots$ inside the plateau and $t_*-d_*=0.405101749835626797962\ldots$. The zero follows by algebra, independently of the displayed rounding. The nonzero determinant also makes this a transverse zero in $(t,d)$. For the chosen family any zero of this mode must solve the same linear system in $(t,dW(t))$, so it requires $t=t_*,d=d_*$. All other bounds exceed $0.038>1/27$.

Consequently the entire family exchanges for $0\le d<d_*$ and does not exchange for $d_*<d<1/27$. At equality the two optimal origins merge. The anchor and second harmonic remain nonzero. Separate interval checks keep all three sites pairwise distinct for $d=0$ and throughout $[0.036,0.037]$, including the merger. Thus $d_*$ is the infimum spread enabling a nonsingular parity change. A merger attains this spread. A regular path of the opposite parity requires strictly more.

## Replay

From the exchange directory run `conda activate torment` and `python -B arb/clock_paths.py` in Command Prompt. [Script](../arb/clock_paths.py) and [log](../arb/clock_paths.log) use the bundled five-coordinate verifier and the archived seed and premises. The computation is a directed interval certificate. The homotopy and sharpness arguments above use those enclosures.
