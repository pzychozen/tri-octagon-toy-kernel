# Where the three zeros meet
## A side-length test for the 3B observer exchange

[Study index](README.md) · [Full interval classification](Order.md) · [Two twelves](Twelves.md)

Open [Three_Zeros_3B.html](Three_Zeros_3B.html) offline. Start with **B = C**, then choose **All six**. Gold is the half-line where A is shorter than the two equal sides. The two pictures magnify different neighborhoods of the same equilateral state. Each shows a small part of the second update. Counts refer to the complete three-update path.

This note builds on Hilmir Frímann Halldórsson's Tri-Octagon [3B investigation](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/fe16d42e255214ee81389b4b43d3e9fb94b48f88/notebook/geometry/exchange) and [side identities](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/fe16d42e255214ee81389b4b43d3e9fb94b48f88/notebook/geometry/lean/modules/Edges.lean). All distances below use the native triangle coordinates. A rotation common to all three labelled vertices is removed at return.

### 1. The two side tests are tests on the original SRG operator

For vertices $z_0,z_1,z_2$ in the complex plane write $A=|z_1-z_2|^2$, with $B,C$ obtained by cycling the indices. Apply the unnormalised operator

$$G=(B+C-2A, C+A-2B, A+B-2C).$$

Its components sum to zero. The mean test $2A=B+C$ is $G_A=0$. The equal-side test $B=C$ is $G_B=G_C$ since $G_B-G_C=3(C-B)$. Cycling gives six lines in the plane of contrasts. At the common zero the triangle is equilateral, provided it has positive size.

Let $g$ be the centroid, $U=\sum_{j=0}^2(z_j-z_{j+1})^2$ with indices modulo three, and $p_\pm=g\pm q$ be the two area-maximizing origins of the published model. Their defining quadratic relation is $9q^2=-U$. Here the squares in $U$ are complex squares. Expanding after translating the first vertex to zero gives

$$3|U|^2=2\|G\|^2,\qquad \|G\|^2=3[(A-B)^2+(B-C)^2+(C-A)^2].$$

Consequently their separation $L$ satisfies

$$L^4=16|q|^4=\frac{32}{243}\|G\|^2=\left(\frac23\right)^5\|G\|^2.$$

Thus the squared sides give the separation even without recovering a spatial orientation. At the 3B merger all three squared sides are about 0.936683850032039. The vertices are distinct. The exponent and numerical coefficient depend on the stated conventions.

**Lean scope.** The five theorems in [SRGGap.lean](../lean/modules/SRGGap.lean) prove the polynomial identities, including the gap formula conditional on the two real components of the quadratic relation. The [extended proof](../lean/modules/Merger.lean) connects the gap to the actual maximizers, including the unique centroid at a positive-size merger and the separate case of collapse. The winding argument and interval computation below are separate.

### 2. One ray determines whether a closed path exchanges the origins

Set $\omega=e^{2\pi i/3}$, $a=(z_0+\omega z_1+\omega^2 z_2)/3$ and $b=(z_0+\omega^2 z_1+\omega z_2)/3$. Direct expansion gives

$$Z=G_A+i(G_C-G_B)/\sqrt3=18a\bar b,\qquad q^2=-2ab.$$

Here $Z$ is a local plotting coordinate. On a path avoiding the common zero both modes are nonzero. The unit direction of the offset in the frame of $b$ is $v=(q/|q|)\bar b/|b|$, so $v^2=-Z/|Z|$. A continuous argument of $Z$ changes by $2\pi w$ over a closed labelled shape loop. The direction $v$ changes by a factor $(-1)^w$. The same holds for the pair of origins after undoing the common rotation.

For a start off the positive real ray and finitely many transverse crossings, $w$ is the number of upward crossings minus the downward crossings of that ray. Its parity follows by simply counting crossings. On this ray $B=C$ and $G_A=2(B-A)>0$.

**Count only crossings of $B=C$ with $A<B$. Odd gives exchange and even gives return.** A tangential touch needs a sign check. If the path reaches the origin the two choices coincide and the rule ceases to assign a continuous label uniquely.

The six distinct lines give twelve rays in $Z$. Each ray has two antipodal lifts in $v$, producing the 24 directions under the published choice of tests. The origin has no defined direction. This count makes no claim about arithmetic heights.

### 3. The small change that reverses six events

Use the published staggered amplitude schedule. Take $S(x)$ equal to zero below 0, $3x^2-2x^3$ on $[0,1]$ and one above 1. Define $L_0(t)=S(18t)S(9-18t)$ and $W(t)=L_0(t)-L_0(1-t)$. Site progress is $(t-dW(t),t,t)$ in the linear amplitude leg, with the synchronous phase kick unchanged. Here $d$ is a fraction of the leg. This is one interpolation family for the unstable 3B relative orbit outside the ordinary vesica launch region.

| Maximum spread | All side events | Winding | Outcome |
|---|---:|---:|---|
| 0% | 36 | −3 | Exchange |
| 3.6% | 38 | −3 | Exchange |
| 3.6608% | 40 | −3 | Exchange |
| 3.6609% | 40 | −2 | Return |
| 3.7% | 40 | −2 | Return |

The two middle neighbors have identical counts for each of the six tests in each update, totaling 14, 14 and 12. The first 14 and last 20 agree in test, companion sign and derivative sign. Events 15–20 occur on opposite rays in reverse order. In the table, μA means $2A=B+C$ and =A means $B=C$, with cyclic substitutions.

| Spread | 15 | 16 | 17 | 18 | 19 | 20 | Gold ray over full path |
|---|---|---|---|---|---|---|---:|
| 3.6608% | μA | =B | μC | =A | μB | =C | 3 |
| 3.6609% | =C | μB | =A | μC | =B | μA | 4 |

**Why the reversal persists locally.** During update two, $W=1$ near the merger. With $h$ the increment from the committed triangle to the prestage, write $a_0=a(z)$, $D=a(h)$ and $E=a(h_0,0,0)$. The mode $a_0+tD-dE$ vanishes at

$$t_*=-\frac{[a_0,E]}{[D,E]},\qquad d_*=\frac{[D,a_0]}{[D,E]},\qquad [x,y]=\Im(\bar x y).$$

The interval calculation gives $t_*\approx0.4417106221990241$ and $d_*\approx0.03660887236339730$. This is a simple zero. The determinant of the Jacobian of $(\Re Z,\Im Z)$ in $(t,d)$ is about −1018.23179. For each of the six linear tests $F$ on this plane the interval for $F_t$ excludes zero. By implicit differentiation each event has a unique local time $t_F(d)$ through the merger with slope $-F_d/F_t$. Sorted by slope, the six are

| Test | =C | μB | =A | μC | =B | μA |
|---|---:|---:|---:|---:|---:|---:|
| Slope | −5.35009 | −0.67647 | 0.19840 | 0.77134 | 1.47623 | 3.51876 |

The slope intervals are disjoint. All six event times agree at the merger, so their order reverses for all sufficiently small movements across it. The two finite schedules were checked separately over the entire orbit. A [second calculation](Order.md) extends the classification over the entire admissible nonnegative spread range. No conclusion about every possible interpolation follows from this family.

### 4. Reproduce the checks

From the repository root with the [geometry prerequisites](../README.md), run

~~~sh
python -B notebook/geometry/replay.py
python -B notebook/geometry/lean/verify.py --jobs 4
~~~

Keep Python assertions enabled. The first Python run rebuilds progress.csv and the viewer. See the [original numerical transcript](result.log) and [combined Lean audit](../lean/checked.txt). The browser plots are rounded samples for illustration.

- The original orbit routines in cross/verify_cross.py and cross/quarter.py, native/seeds.json and the M2/M3 input receipts in premises/ come from the Tri-Octagon observer review. The replay uses the enclosed host and parameter bounds as premises.
- cross/check_gap.py applies the SRG operator directly to squared sides and derivatives. Interval subdivision reproduces all 194 published side_events.csv rows across 3A, 3B and 4 for chord and staged paths, including dyadic brackets, companion signs and derivative signs. The same script evaluates the merger and slope enclosures.
- cross/spread_events.py subdivides the five perturbed paths at every change of polynomial. Each isolated event has a sign change, a derivative separated from zero and a nonzero companion. The signed ray count agrees with a separate winding check using half-plane bounds and a rotated ray.
- In progress.csv the spread is in millionths, updates start at zero, and each time is a rounded fraction of the specified leg. For eqA the test is $G_C-G_B$ and the companion is $G_A$. For meanA the two are reversed. Labels B and C cycle the indices. cross/trace.py checks the two event sequences and renders the offline viewer from viewer.in.
