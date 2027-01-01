# The two observing origins of a Paper G triangle

**Research note · Tri-Octagon / SRG · 1 January 2027**

[Explore the four experiments offline](lab.html) · [Read the proof of first entry](First.md) · [Inspect the arithmetic cases](steps.csv) · [Reproduce the checks](REPLAY.md)

The prescribed Fourier start has one origin attaining the twelfth. Its first Paper G update has exactly two. Under the stated matching and labelling, the first visits to the original open box $U_+$ occur at 197 and 198. Lean checks both the visits and the exclusion of every prior state.

Along a closed deformation of a labelled triangle, a continuously tracked maximizing origin can be forced to return as the other origin. The score can remain constant throughout. This statement concerns the geometry of observing a family of prepared states. This construction alone makes no assertion about paths between native Paper G updates.

## 1. Which twelfth is it?

Use the [Paper G manuscript at the specified revision](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex). The two circle centres are separated by their common radius $R$. Label the left centre, upper intersection and right centre $A,B,C$. Write $O$ for the midpoint of the base, $C_+$ for the centroid. The triangle is equilateral. Its altitude is $\sqrt3 R/2$ and $|OC_+|=\sqrt3 R/6$.

For three complex displacements $y_j$ define
$$
 I=\sum_j|y_j|^2,\quad B(y)=\sum_j y_j^2,\quad
 C=(\det(y_1,y_2),\det(y_2,y_0),\det(y_0,y_1)),\quad
 M=\frac{\|C\|^2}{3I^2}.
$$
A determinant is twice a signed triangle area. At the centroid the subtriangles have equal areas and $I=R^2$. In the stated clockwise order each component of $C/I$ is **negative**, with magnitude $\sqrt3/6$. Hence
$$
 M=|OC_+|^2/R^2=1/12.
$$
Reversing orientation flips the signs. The score stays positive. At $O$ the base determinant vanishes and $M=2/25$. The equality at the centroid depends on the equilateral shape. For instance, changing the distance between the circle centres to $2R/\sqrt3$ makes the *midpoint* attain the same ceiling while $|OC_+|^2/R^2=2/27$.

Preparing tangent coordinates from the drawing is an additional modelling choice. In a frame scaled and rotated so the first centroid displacement is 1, the three centroid displacements are exactly $F=(1,\omega,\bar\omega)$, $\omega=(-1-i\sqrt3)/2$. For $p(t)=C_++t(O-C_+)$ the intensity-matched state is
$$
 x(t)=\frac{F+(t\omega/2)\mathbf1}{\sqrt{1+t^2/4}}.
$$
The sign of the common offset follows from subtracting the new origin. The printed centroids of physical faces do not move. Only $t=0$ is the original M3 launch. [Axis proofs](../lean/modules/Axis.lean)

## 2. Exact split and a way to measure it

For a fixed state $z$, look from $o$ by setting $y_j=z_j-o$. The Gram identity gives
$$
 12M=1-\frac{|B(y)|^2}{I^2}.
$$
Write $g=\sum_j z_j/3$, $D=\sum_j(z_j-g)^2$, using complex squares **without conjugation**. Then $B(y)=D+3(o-g)^2$. For any noncollapsed triple the full set of origins attaining $1/12$ is
$$
 \boxed{p_\pm=g\pm\sqrt{-D/3}}.
$$
A branch choice merely labels the pair. They merge precisely for an equilateral triangle. Distinct collinear points and two coincident sites still give two origins. If all sites coincide the common origin has zero intensity and all remaining origins give $M=0$. There is no twelfth in that case.

For the actual first Fourier update the three phase kicks vanish. The unequal real gains are $0.4,\ 0.411044823523020485,\ 0.6676551730186205$. The squared side lengths cease to agree. The original origin gives $M\simeq0.0723394880$, the new centroid gives $0.0734744416$, and the two optimal observations each give exactly $1/12$. In native units the origins are about $0.58717681$ apart. Recentring is diagnostic only. Feeding a recentered state into a subsequent update changes the experiment. [Shape and first-update proof](../lean/modules/Origins.lean)

**The signed readout resolves the pair.** Let $\Gamma=\sum C_j$ and use the existing Paper G readout
$$
 W=\left(C_1-\tfrac12(C_0+C_2),\;\tfrac{\sqrt3}{2}(C_2-C_0)\right).
$$
Centroid reflection preserves $I,\Gamma$ and reverses $W$. At either maximizer, writing $I_*,W_*$ in the same units, we get the exact distance law
$$
 \boxed{16\|W_*\|^2=9 I_*|p_+-p_-|^2.}
$$
Indeed the centred readout has $W=0$. Moving to a maximizer adds $3|D/3|$ to the centred intensity, leaves $\Gamma$ fixed and cancels the bilinear square. Subtraction of the two intensity identities gives the formula. Thus the signed vector distinguishes the origins exactly when they are distinct. The unsigned norm retains their spacing. [Signed proofs](../lean/modules/Signed.lean)

There is also a cubic test. For $Q(q)=\prod_j(q-z_j)$, the map $q\mapsto g+i\sqrt2(q-g)$ takes the critical points of $Q$ bijectively to the maximizing origins for a noncollapsed triple. Indeed, $Q'(q)=3(q-g)^2-D/2$ where $D=B(z-g)$. [Lean identity](../lean/modules/Critical.lean)

## 3. The origin can come back on the other side

Open **04 · Origin exchange**, follow gold, and move from **Start** to **Return**. All three labelled vertices return. Gold and aqua have exchanged places.

Use the independently constructed family
$$
 w=e^{i\theta},\quad z_j=F_j-\tfrac12 w^2\overline{F_j},
 \qquad 0\le\theta\le\pi.
$$
It has centroid zero and $\sum z_j^2=-3w^2$. Its two maximizing origins are exactly $w,-w$. Throughout the path the intensity is $15/4$, the unshifted score is $3/100$, the signed area is nonzero and the two origins stay two units apart.

For any continuous choice $p(\theta)$ of a maximizing origin, $|p(\theta)-w(\theta)|$ takes only the values 0 and 2. The intermediate value theorem makes it constant. Therefore **every** such choice satisfies $p(\pi)=-p(0)$. The ordered triangle depends on $w^2$ and so closes after one half-turn of $w$. Two circuits restore the initial label. This is the square-root branch exchange in the actual three-channel readout.

**A sharp distinction at the twelfth.** Fix any $0\le t\le1$. Consider the whole set of labelled, noncollinear states with unshifted score $M(x(t))$. A continuous rule assigning a maximizing origin to every state in that set exists **if and only if $t=0$**. At the ceiling the constant choice zero works. For $t>0$ replace $w$ above by
$$
 w=\rho(t)e^{i\theta},\qquad \rho(t)=\frac{t}{1+\sqrt{1+t^2/2}}.
$$
This smaller loop has precisely the requested score and the same transfer ratio. It still closes and forces the swap. Each loop has constant positive intensity, so a single rescaling can also put it at intensity 3 without changing this reasoning. At $t=0$ the smaller loop collapses. The displayed unit-radius example makes the swap easy to see.

A rule using only the instantaneous labelled state can choose a branch with a discontinuity. Continuous tracking instead needs knowledge of the path or a retained branch label. The argument concerns the geometric observation rule only. [Deformation](../lean/modules/Deform.lean) · [Exact radius](../lean/modules/Radius.lean) · [Exchange and selector theorem](../lean/modules/Exchange.lean)

## 4. What exactly happens at ticks 197 and 198?

The clock starts at zero, before any update. Wells and labels are fixed. Both inputs have intensity 3 initially. Subsequent intensities evolve freely. The chosen representative uses the nonzero host projection to remove common rotation. $H$ denotes complex conjugation in this chart.

| Start | Initial M | M after one update | First $U_+$ | First $H(U_+)$ | First of either |
|---|---:|---:|---:|---:|---:|
| $C_+$ | 1/12 | 0.07233949 | **197** | 196 | 196 |
| $O$ | 2/25 | 0.07606065 | **198** | 199 | 198 |
| Reflected $O'$ | 2/25 | 0.00089585 | 166 | 165 | 165 |
| $t=1/2$ | 24/289 | 0.07949078 | 217 | 216 | 216 |
| $t=-1/2$ | 24/289 | 0.02337312 | 202 | 203 | 202 |
| $t=2/3$ | 33/400 | 0.08094153 | 201 | 202 | 201 |
| $t=-2/3$ | 33/400 | 0.04052887 | 202 | 201 | 201 |

The one-tick gap holds for first entry into the specified $U_+$. Counting either phase gives a two-tick gap. These are entry times into a certification box. One cannot infer the time at which a trajectory first belonged to an attracting basin. Within the original strict $U_+$ test, the fifth coordinate already excludes all 197 + 198 earlier states. The later, stronger capture bounds establish convergence to the same selected cycle on opposite parities, allowing a separate limiting common rotation for each launch. Lean verifies this throughout $|\mu-1/200|\le2^{-1424}$. This is a small certified neighborhood. Its size does not locate the nearest phase change.

The conjugate visits, other preparations and grid checks use independent directed intervals. All 1,026 original grid cases and all 38 orientation controls matched. Exchanging which vertex lies opposite the midpoint gives first visits **199, 198, 289** for A, B and C while preserving the initial score. Keeping wells fixed makes these genuinely different launches. The unscaled version omits the intensity divisor. The unscaled reflected endpoint enters at 192. The sample has 21 positive-side parity changes with matched intensity and 19 without it, plus five on the reflected side under either rule. These counts depend on the grid.

[First-visit theorem](../lean/modules/VesicaFirst.lean) · [Convergence theorem](../lean/modules/VesicaPair.lean) · [Visit data](visits.csv) · [Orientation controls](controls-checked.csv)

## 5. How 309, 32 and 33 enter

The candidate transfer statistic probes the sensitivity of the native one-step output intensity to opposite changes in the wells on each of the three edges. Sum the symmetric second differences divided by $2h^2$, $h\ne0$, and divide by input intensity. Phase rotations preserve each prestage length. Each site belongs to two edges, so the response is exactly $2\varepsilon^2$. The historical onsite coefficient $\varepsilon=1/20$ gives $1/200$. The diagram alone leaves that coefficient free. The chosen $\mu$ also equals $1/200$ in the capture experiment and plays a separate role.

Adopt the common-scale comparison from the [309 study](../309/README.md). Equate the ratio of the inner and outer offsets from the closest factor rectangle to the response divided by $M$. On the signed segment this amounts to
$$
 M(t)=\frac{1-t^4/(4+t^2)^2}{12},\qquad
 q(t)=\frac{3(4+t^2)^2}{400(2+t^2)}
      =\frac{v-u}{K+u+v},\quad uv=K+1,\quad u<v.
$$
Here the pair minimizes the factor sum. The left-hand ratio is even and strictly increasing on $[0,1]$, from $3/50$ to $1/16$. This exact range and the closeness condition force two cases.

* **32 finite steps** have $u\le14$. The inequalities bound $v\le237$, allowing exhaustive proof. The largest of these steps is 3261.
* **One infinite family** has $u=15,\ v=p$, with $p\ge397$ prime, giving $K=15p-1$. The first is 5954. For $v>u^2$, a composite $v$ would give a closer pair by moving a proper factor of $v$ to $u$.

The centroid selects **309** alone. The midpoint has **no** closest-factor match. For a general noncollapsed state, observing it at either maximizing origin satisfies the 309 comparison. The first native Fourier update without moving the origin loses every step match. This distinguishes an observer-selected equality from a conserved equality.

**Exactly one ratio occurs at two different steps.** The pairs are $(4,6)$ and $(15,523)$.
$$
 K=23,\ 7844,\qquad \frac{6-4}{23+4+6}
 =\frac{523-15}{7844+15+523}=\frac2{33}.
$$
Both meet at $t=2/3$ with $M=33/400$, exactly 99% of the twelfth. Each also occurs at the reflected point. The two arithmetic labels specify the same launch at fixed sign. The classification counts 32 individual steps and infinitely many further steps. Counting the latter as one family is a useful description. It gives no proof that a 33rd physical entity is required.

Along the prime family the matching positive position $t_p$ obeys
$$
 q(t_p)=\frac{p-15}{16p+14},\qquad
 t_p\longrightarrow1,\qquad p(1-t_p)\longrightarrow\frac{1905}{16}.
$$
Thus the limiting midpoint never has to be reached by an individual arithmetic step. A separate interval calculation certifies the following *uniform* result at the nominal Paper G parameters. For every prime $p\ge4{,}000{,}000{,}000$, the signed launches $+t_p,-t_p$ first visit $U_+$ at **198 and 166** respectively. They have the same parity. This sufficient bound comes from enclosing neighborhoods of both endpoints. We have not located the least cutoff or derived any arithmetic necessity for their difference of 32.

[Transfer](../lean/modules/Native309.lean) · [Segment comparison](../lean/modules/Segment.lean) · [Classification](../lean/modules/Tail.lean) · [Rate](../lean/modules/Rates.lean) · [Uniform interval check](corridor.py)

## 6. What would test the boundary hypothesis next?

On a native trajectory the set of best origins is well defined. Following one through time adds a choice of how to connect observations between discrete ticks. A direct test would be to specify that connection in advance, enclose the path of $-D/3$ away from zero and compute its winding around zero over a closed return in a fixed gauge. Odd winding would exchange the two labels. A trip through zero would allow merger and would require a different rule. The constructed loop proves a geometric obstruction to a continuous state-only choice. Any application to the discrete map must specify the interpolation and gauge used between native states.
