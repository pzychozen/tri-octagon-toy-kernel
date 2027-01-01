# The clock inside 3B

**A geometrical addendum to [When the observer changes sides](output/pdf/When_the_observer_changes_sides.pdf) · 1 January 2027**

[3B clock and side-length lab](The_3B_Clock.html) · [Where 45° appears](source/Where_45_Appears.html) · [Both halves of the diamond](Diamond_Reviewed.html) · [Replay](REPLAY.md) · [Lean](../lean/README.md)

A triangle returns to its original shape after three updates, up to a common rotation. Two points observe it equally well. If we follow one point continuously, will it come back as its partner?

**The saved triangles alone cannot answer.** In the 3B example we hold every committed triangle, every intermediate amplitude result and every phase kick fixed. Changing how the sites move along the very same segments changes the answer. We can calculate the sharp threshold for changing the result.

For the second experiment, mark a side and look for two simple relations among lengths. This gives an octagon without measuring any angle. Allow each side a turn and **three interleaved octagons give 24 directions**.

![The 3B side-length experiment showing the interleaved directions](compass.png)

## 1. Which geometry is moving?

The starting construction comes from Hilmir Frímann Halldórsson’s vesica. The update is the simultaneous recurrence in [Paper G, §2](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex). Its well labels remain fixed. No extra normalization, fold or physical duration is inserted into the update. The nominal M3 coefficient keeps the given offset $1/200$.

For a noncollapsed complex triple $z$, write $g$ for its centroid, $\omega=e^{2\pi i/3}$ and

$$
a=(z_0+\omega z_1+\omega^2 z_2)/3,\qquad b=(z_0+\omega^2 z_1+\omega z_2)/3 .
$$

The two origins attaining the upper area score $1/12$ and, where $b\ne0$, their bearing in the moving frame satisfy

$$
p=g\pm\sqrt{\delta},\qquad
\delta=-\frac13\sum_j(z_j-g)^2=-2ab,\qquad
d=\frac{p-g}{b},\qquad d^2=-2a/b .
$$

On a path with $ab\ne0$ the shape ratio $a/b$ is independent of common rotation and translation. A return of the labelled triple up to rotation closes this ratio. A continuous choice of origin exchanges with its partner exactly when the winding of the ratio is odd. [Parity proof](../lean/modules/Parity.lean) · [Protocol](PROTOCOL.md).

### Three relative returns

The unmodified map has the following isolated relative returns. Signed counts concern the shape ratio. A straight chord joins states after alignment to the common host. The staged path first follows the actual amplitude displacement and then turns each phase through its computed kick.

| Orbit | Updates | Rotation | Chord winding | Staged winding | Relative diagonal crossings, chord / staged |
|---|---:|---:|---:|---:|---:|
| 3A | 3 | +179.966° | −1 | −1 | 4 / 10 |
| 3B | 3 | +121.995° | 0 | −3 | 0 / 6 |
| 4 | 4 | −0.123° | −1 | −1 | 4 / 10 |

Two interval calculations establish these orbits, their shorter-period exclusions and windings. They share Arb and the parameter receipts. The first solves seven equations and follows phase increments. The second uses five equations and counts ray crossings. The three examples are unstable. All have a channel above 5.587 at every tick. The Lean [sharp confinement theorem](../lean/modules/Confinement.lean) excludes approaching any of them from a state whose channel magnitudes are at most 5. **An exchanging return in the usual bounded region remains open.** [Orbit certificates](proof/Returns.md).

The [ordinary preparations](../vesica-g/README.md) approach the selected two-cycle, whose observers return on both reconstructions. In the registered two-face drawing there are four distinct maximizing origins after the first update. Their closest cross-face approach on ticks 1–301 for a centroid launch is about 0.001977893 at tick 15. Of 1,026 paired preparations, the upper face enters the reference window first 504 times and the lower face 522 times. A rational control gives visits at 0 and 3, defeating universal adjacency. [Cycle and window proofs](proof/Cycle.md) · [Mirror checks](diamond.log) · [Geometric fold](proof/Fold.md).

## 2. How much freedom is there between ticks?

Write $P$ for the amplitude prestage and $\kappa_j$ for the simultaneous kicks. Each path under comparison passes through the three recorded states $z,P,F(z)$ in order. During the amplitude leg use

$$
z_j(t)=z_j+\tau_j(t)(P_j-z_j),\qquad
D=\max_t\left(\max_j\tau_j(t)-\min_j\tau_j(t)\right).
$$

The clocks are continuous with common endpoints 0 and 1. During the kick use $P_j e^{it\kappa_j}$ on a new unit interval. No site recomputes its displacement from a partly advanced neighbour. The first lab compares four cases in the [specified smooth family](proof/Paths.md).

| Maximum site spread | Whole-cycle shape winding | Result |
|---:|---:|---|
| 0 | −3 | Exchange |
| 0.036 | −3 | Exchange |
| 0.0366088723633972969… | Undefined | Origins merge |
| 0.037 | −2 | Return |

The threshold is sharp within this class. At a zero of one monitored linear form, write $0=a_0+\sum_j \tau_j D_j$, $B=\sum D_j$ and $\ell_j=\det(B,D_j)$. Since $\sum\ell_j=0$, projecting perpendicular to $B$ yields

$$
2|\det(a_0,B)|\le D\sum_j|\ell_j|.
$$

The least bound over three ticks, both Fourier modes and the host anchor occurs for the first mode in the **second** update. The maximizing clocks in the inequality actually produce a zero at local progress $0.4417106221990241\ldots$ with site A at $0.4051017498356268\ldots$. The three sites stay distinct. The equilateral triangle has just one optimal centre at this instant.

Below this bound, straight interpolation between the three clocks and synchrony stays clear of mergers. At the bound every regular schedule still has the original parity. There are regular schedules with the opposite parity arbitrarily close above it. Above the bound the full schedule matters. These figures are dimensionless progress fractions. [Interval bounds](arb/clock_paths.log) · [Determinant and progress lemmas](../lean/modules/Progress.lean) · [Sharp equality calculation](../lean/modules/Realize.lean) · [Comparison theorem](proof/Compare.md).

### There is a natural class with a definite answer

If a single progress fraction $r$ applies to all onsite terms and a single fraction $s$ applies to all graph terms, those fractions can differ. With $T=\sum z_j$ and $c=1+3(r-s)/5$, the resulting triple is exactly

$$
c\left[z+\frac{r}{c}(P-z)\right]+\frac{s-r}{5}T .
$$

Here $2/5\le c$ and $0\le r/c\le1$. Thus the shape takes its values along the same chord with a changed parameter, possibly retracing. Any continuous optimal bearing on the chord can be followed by composition. The two endpoints still agree with the original ones. This explains why changing the balance of the two common terms alone cannot change exchange.

On each kick of 3B, even independent continuous phase progress fractions in $[0,1]$ preserve parity. Across the whole three-dimensional progress cube both Fourier modes divided by their own starting values have positive real part. Their ratio cannot be negative real. A continuous square root beginning at +1 therefore stays on the same branch. [Three certified boxes](kicks.log) · [Algebra and continuity](../lean/modules/Progress.lean).

These restrictions determine the exchange result for a broad class. The recurrence does not supply the trajectory or an elapsed time between updates.

### Why simply taking smaller autonomous steps fails

An isolated three-cycle in the rotation quotient obstructs an autonomous continuous-time evolution on that quotient. Commuting fractional steps would have to move the isolated point continuously through other fixed points of the third iterate. In the original coordinates the corresponding statement applies to common-phase-equivariant semigroups with time-one map $F$, even with right continuity only at this state. [Exact hypotheses and interval bridge](proof/NoFlow.md).

An independent obstruction to a reversible flow already holds inside radius three. Take $m=\sqrt{8/3}$ and $n=\sqrt{(7+k_1)/3}$. The triples $(m+1,n-1,1)$ and $(m-1,n+1,1)$ have the same sum, identical positive prestages and hence the same next state. They are distinct even modulo rotation. This excludes an invertible flow agreeing there. [Collision proof](../lean/modules/Collision.lean). Explicit time dependence, additional state and observation rules fall outside these obstructions.

## 3. When does the triangle pick eight?

An exchange alone covers **every line orientation**. Project the moving bearing perpendicular to any test line. Its final sign opposes its initial sign, so it vanishes somewhere, possibly at an endpoint. The opposite observer supplies the other direction. Selecting any particular polygon needs a rule.

The [relative construction](source/README.md) compares the initial and perpendicular axes with the directions of equal squared projection. Independent interval checks using only squared distances recover all 34 relative diagonal brackets and signs. The seven perpendicular crossings are separate. [Diagonal check](ruler.log) · [Perpendicular check](proof/Quarter.md).

For a rule independent of the initial orientation, let $A,B,C$ be the **squared** lengths opposite sites 0, 1 and 2. Mark $A$. Record either of the events

$$
B=C\qquad\text{or}\qquad 2A=B+C .
$$

In the centred plane of squared lengths, exchanging $B$ and $C$ fixes the line $B=C$ and negates vectors along the perpendicular line $2A=B+C$. Neither test uses an angle. Direct expansion gives

$$
2A-B-C=9|b|^2\Re(d^2),\qquad
\sqrt3(C-B)=9|b|^2\Im(d^2).
$$

With $v=d/|d|$, the marked event is **equivalent to $v^8=1$**. Allowing any one of the three marks gives **exactly $v^{24}=1$**. One way to see this is to factor $\Im(d^{12})$ with $x+iy=d^2$. The factors are $2xy(x^2-3y^2)(3x^2-y^2)$. They vanish on precisely the six side comparisons. Every exchange realizes all the selected directions. [Side identities](../lean/modules/Edges.lean) · [Every-line proof](../lean/modules/Compass.lean) · [Both directions of the theorem](../lean/modules/Realize.lean).

On synchronous 3B each tick has all twelve signed lines, eleven on the amplitude leg and one during the kick. Both observers give 24 directions in each tick. The entire three-tick return repeats the set three times. The straight host-aligned chords have zero such events. [Complete event table](side_events.csv).

This selects an octagon **conditional on marking a side and using both tests**. The weakest well gives a reproducible label for the first experiment. Nothing in the update requires that particular readout. The 24 directions do not establish a connection to 24 arithmetic heights or a physical fold.

## Evidence

The Lean modules prove the algebra, continuous transport implications, selected-cycle results, confinement and flow obstructions under their stated premises. The new orbit boxes, phase counts, spread threshold and event brackets are directed interval computations. The laboratories use rounded coordinates for display. [Reproduce the checks](REPLAY.md) · [Geometry index](../README.md).
