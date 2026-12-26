# NGI 19 · What can a clock know before it looks?

## A current cue and a forecast answer different questions

Use the [Lab step](../../notebook/TriOcta_Lab/kernel_torment/core.py) with phase correction, offsets and noise zero. Write $x_t=\Omega_t/\|\Omega_t\|$ for nonzero samples, $P=\mathbf1\mathbf1^*/3$, $B=I-P$, $C_t=\|Px_t\|^2$ and $Q_t=(2C_t-1)^2$. At $g=2/3$ the isolated graph is $H=P-B$, so $H^2=I$. The ideal squared overlap is $Q_t$ at odd delays and 1 at even delays.

The pilot's meeting at tick $t$ uses $Q_t$ to imitate a verdict on the flight **from** $t-d$. A departure at $t$ needs access and a match **at** $u=t+d$. Its own-payload score is $S=|x_t^*x_u|^2$. Evaluating $Q_u$ when choosing that departure would read the future. The three quantities agree for the ideal odd half-turn. Equality of accepted packet sets under two routing rules does not prove equality of their tests.

For general $g$ let $r=1-3g$, $M=P+rB$, $v=M^d\Omega_t$. Orthogonality gives a causal graph-only forecast, with $C=C_t$,

$$
G=\frac{(C+r^d(1-C))^2}{C+r^{2d}(1-C)},\qquad
C_u^{\rm graph}=\frac{C}{C+r^{2d}(1-C)}.
$$

Even without the onsite term, the 0.99 decisions can disagree in either direction at $g=0.6625,\ d=15$.

| Initial $C$ | $Q_t$ | $G$ | Graph $Q_u$ |
|---|---:|---:|---:|
| 0.0024 | 0.990423 | 0.988344 | 0.986063 |
| 0.9972 | 0.988831 | 0.990661 | 0.992329 |

These are constructed examples. The actual error splits as $S-Q_t=(G-Q_t)+(S-G)$. Iterating the unnormalized recurrence gives

$$
\Omega_u=v+E,\qquad
E=\sum_{i=0}^{d-1}M^{d-1-i}\epsilon\,
\Omega_{t+i}\odot(k-|\Omega_{t+i}|^2).
$$

For $v\ne0$, $|S-G|\le\min(1,\|E\|/\|v\|)$. Indeed the difference of the two unit-line projectors has operator norm equal to the sine of their angle, by diagonalizing on their span. Projecting $v=\Omega_u-E$ perpendicular to $x_u$ bounds that sine. At $|r|\le1$ the sum of the onsite norms bounds $\|E\|$. This is a retrospective error audit unless an independent envelope is available at launch. It says nothing about an unrelated sender.

## When a dark route stays dark

Freeze Z, windows, poles at the cut, and all pending flights. Continue with unchanged poles. If **no same-gap meeting** occurs on the entire remaining replay, every policy restricted to changing poles only at such meetings produces that same routing suffix. Otherwise consider the first differing action. Identical earlier departures give identical arrivals and no legal trigger there, a contradiction. This includes contacts at other letters. A long quiet prefix or absence of accepted packets alone cannot prove permanent darkness. The [0° seed 24 obstruction](../NGI_18_Encounter/theory.md) concerns local flips at fixed delay. An override of the viable source outside a meeting changes the premise.

An alternative departure replaces one flight, preserving release count. With original contact indicator $c$, alternative $c'$ at $u$, and fixed would-pass bit $A$, the direct change in accepted count is $(c'-c)A$. Its absolute value is at most one. A new meeting can change later flights under feedback. Report that continuation separately. If a genuine match is worth one, price a false match at $f$, each override at $b$, each comparison at $h$ and each cue at $q$. For differences from the twin,

$$
\Delta U=\Delta Y_{\rm own}-f\Delta Y_{\rm foreign}-b\Delta N_{\rm override}
-h\Delta N_{\rm read}-q\Delta N_{\rm cue}.
$$

Count failed probes too. Restoring the old direction on the next departure can add another hardware transition if pricing transitions instead. These are chosen costs on an observer.

## Six openings and a blind sentinel

The [047 masks](../../notebook/047_Torus_Return/gates.md) give six slots per end on the aligned twelve-tick grid. Z can remove slots. Neither steering choice creates a release on a closed end. With one hidden useful slot among six, a blind sentinel inspecting at most $m$ distinct slots finds it with probability at most $\min(1,m/6)$ under a uniform independent location. Couple the draws to an empty world. Until the first hit every observation and action agrees. The empty-world inspection set covers at most $m$ locations. This also bounds worst-case success of randomized blind search by averaging. A deterministic blind schedule can miss every time if $m<6$.

For the [sentinel experiment](sentinel/check.mjs) on empty background, let $k$ be the number of distinct selected-end residues modulo 12 among the passing packets of a burst. A uniformly chosen fixed slot triggers at least one alarm with probability **exactly** $k/6$. All earlier background verdicts are negative. Cycling the slot visits all six over 72 ticks, yet a burst can end before the relevant poll. On [8166](sentinel/seed8166.csv), ticks 162, 174, 186 and 198 share lower slot 3. Fixed lower slot 3 wakes at 163, cycling wakes at 187, and polling the upper end never triggers.

Under identical polling, a one-bit wake command buys only the next 24 listening ticks. The outer reader loses the triggering packet. On silence a single isolated positive therefore cannot produce an outer match. Direct inspection with the same wake schedule gets a superset of both genuine and false matches, with identical total comparisons and no command cost. Splitting may still save expensive outer checks if the inner reader is cheaper. With $p$ probe comparisons, $a$ alarms and unit prices $c_i,c_o,c_w$ for inner, outer and command, the split is cheaper exactly when $p(c_o-c_i)>a c_w$. This holds for matched schedules and equal idle costs.

For $n$ cyclic slots and a uniformly placed burst of length $w$, each inspection covers at most $w$ starts, so success is at most $\min(1,mw/n)$. A guaranteed hit requires every cyclic spacing between probes to be at most $w$. With one probe per eight contacts and a four-contact burst, periodic phase averaging reaches at most half the bursts. Under the pilot's 48 allowed starts and eight distinct probes, arbitrary schedules cover at most $32/48$ starts before grading. These bounds concern contact with the burst. Acceptance also requires a passing signature. A cue correlated with useful slots changes the blind-search assumption. No spontaneous reopening or physical transfer follows.
