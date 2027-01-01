# Independent checks on the three relative returns

**All three survive.** [The second verifier](../source/cross/verify_cross.py) reads the guesses in `native/seeds.json` and the historical M2 and M3 parameter receipts. It does not import the search, the first certificate, their derivative routines or their outputs. It uses the same Arb arithmetic library with a different root system and a different winding algorithm. [Recorded outputs](../arb/results.jsonl) are in seed order.

**Each return lies outside every orbit launched with all three channel moduli at most 5.** This includes the intensity-3 launch family. The exclusion holds for every tick, even after a freely chosen common rotation. It does not exclude other relative returns in the lower-amplitude region.

| Case | Period | Rotation in radians | Trace in rotating frame | Lower bound on largest channel at every tick | Chord winding | Staged winding |
|---|---:|---:|---:|---:|---:|---:|
| A | 3 | 3.140990711605 | 536.9922 | 6.740 | 1 | 3 |
| B | 3 | 2.129220319193 | 131.4251 | 5.587 | 0 | 3 |
| C | 4 | −0.002143377031 | 2705.4067 | 6.733 | 1 | 5 |

The windings in the table concern the discriminant in the host frame. An odd value exchanges the two roots. The nearest assignment between committed pairs gives no exchanges in the host frame and exchanges for A and B in the laboratory comparison after correcting the final rotation. These differences show why an explicit tracking rule matters.

## Independent return certificate

Let $v=F^n(z)$. Fix $z_0>0$ real and solve five real equations,

$$
 |v_0|^2-z_0^2=0,\qquad z_0v_j-v_0z_j=0\quad(j=1,2).
$$

The common rotation is recovered as $v_0/z_0$. The second implementation evaluates the phase map with sines of three times the differences of arguments. It checks that the prestages stay off the argument cut whenever evaluating derivatives. The derivative uses $d\arg p=\operatorname{Im}(dp/p)$ and the product rule on the five constraints.

At 352 bits the Newton iterates propose centres $x$ and real preconditioners $D$. For each closed cube of radius $r=2^{-116}$, the program checks with intervals
$$
\|I-DJ\|_\infty<1/2,\quad \|D f(x)\|_\infty<r/4.
$$
The iteration $y\mapsto y-D f(y)$ contracts the cube into itself. Invertibility of $DJ$ implies invertibility of $D$, so its fixed point is a root. The derivative test also passes on larger concentric cubes of radii $2^{-27},2^{-27},2^{-30}$, respectively. Each argument applies throughout the supplied M3 phase-strength interval. The M2 host box enters only the observation. Every smaller positive time fails a channel-magnitude equality, proving the stated minimal periods modulo common phase. Both period-three returns have different rotation factors. The absolute trace exceeds six in real dimension six, so a multiplier has modulus above one. The symmetry direction is neutral.

## Independent crossing count

On each interpolated path evaluate
$$
\delta=-\tfrac19\sum_{i<j}(z_i-z_j)^2,\qquad H=\sum_i u_i z_i .
$$
The winding of $\delta\overline H^2$ equals that of the host-aligned discriminant. Positive real normalizers may be discarded. Gauge the vertices before taking the straight chords. For staged paths work in laboratory coordinates throughout the simultaneous amplitude segment and the subsequent phase rotation. The products already cancel the final common rotation.

The code rotates the test ray by a fixed nonzero complex multiplier and bisects each segment until one Cartesian component of each tracked product has certified strict sign. On a half-plane that misses the positive real ray the contribution vanishes. In the right half-plane the sign change of the imaginary part gives the net crossing, even if multiple crossings occur. All subdivision endpoints avoid the ray. Thus each product stays nonzero, and additivity gives the integer winding without unwrapping an angle. The two harmonic windings and the shape winding provide further checks. For nearest matching the verifier separately multiplies the signs of real inner products between successive principal roots, rejects ties and checks the closing rotation.

The first certificate's use of a seven-variable shooting system, analytic derivative, phase increments and half-plane subdivisions is consistent with these results. A few interpretation limits matter. The first script's printed clearance numbers bound its three coordinates along the specified interpolations. They are not distances between optimal origins. Neither its rounded display states nor the tiny endpoint residual alone certify a return. Exact closure in the host chart follows from the enclosed root and phase equivariance. These checks concern isolated relative cycles and specified interpolation conventions. They do not identify the unique path between discrete samples.

## Exact confinement

[Confinement.lean](../../lean/modules/Confinement.lean) proves the sharp invariant-radius interval for the actual step in `TriOctagon.Alternating.paper`. Set $M(z)=\max_j |z_j|$, $K=6.35310346037241$, $a=\sqrt{(12+K)/3}$. For $R>0$,
$$
 \boxed{\{M\le R\}\ \text{is forward invariant}\ \Longleftrightarrow\
           a^3/6\le R\le5.}
$$
The lower endpoint is approximately 2.5219190183. Radius zero is trivially invariant. The proof uses only the fact that the kick preserves every modulus. For $r=|z_j|$, the prestage is
$$
 P_j=\tfrac{12+k_j-r^2}{20}\,z_j + (z_{j-1}+z_{j+1})/5 .
$$
The neighbors contribute at most $2R/5$. For the positive radial contribution, $2a^3-r(3a^2-r^2)=(a-r)^2(2a+r)\ge0$. For a negative coefficient use $r^2\le25$ and $k_j\ge1$. Both contributions have magnitude at most $3R/5$ on the stated interval.

The extremizers show necessity. Below $a$ the uniform launch $R$ expands at the largest well. From $a$ up to the lower cutoff, put $a$ at that well and $R$ on both neighbors. Above 5, put $R$ at the smallest well and $-R$ at both neighbors. Its new magnitude is $R(R^2-5)/20>R$.

A launch with intensity at most 9 has $M\le3$ and every future intensity at most 27. In particular this covers every normalized signed-segment input. More generally, every launch with $M\le5$ stays at least 0.587 away in at least one channel from each certified witness phase, even after common rotation. The numerical lower bounds on the witnesses are Arb checks. Invariance, sharpness and the conditional separation bound are Lean theorems.

## Replay

From the exchange directory in Command Prompt, with python-flint available, run

```bat
conda activate torment
python -B ../lean/verify.py
python -B source/cross/verify_cross.py
```

The Lean check covers 17 named theorems. The main theorem, all-ticks intensity bound and separation statement report only `propext`, `Classical.choice` and `Quot.sound`.
