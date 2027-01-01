# Why 309? Four starting phases and a sharp lower bound

**Research note · Tri-Octagon / SRG · 1 January 2027**

[Open the offline lab](lab.html) · [Paper G](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex) · [Continue to Vesica G](../vesica-g/README.md)

The three-channel model yields a twelfth in two distinct ways. The phase rule fixes a twelfth of a turn. The Fourier input reaches a sharp value of one twelfth for a dimensionless area statistic. A transfer between channel wells gives one two-hundredth at the existing Paper G coefficient. None of the three definitions needs either target fraction.

**The new result is conditional.** Compare the two positive statistics by the same horizontal scale at the first shared SRG height. Then 309 is the unique step at the edge of the attainable ratios. In a reflection-symmetric family the comparison has precisely four zeros. The very first native update of the Fourier input loses the match for every step. The physics has no known law requiring the proposed comparison.

## 1. What was fixed before this calculation?

Use the simultaneous native update on three complex channels, with indices taken modulo three,

$$
 v_j=x_j+\varepsilon x_j(k_j-|x_j|^2)+g(x_{j-1}+x_{j+1}-2x_j),
 \qquad F_j=v_j\exp\left(i\lambda\sum_{a=j\pm1}
                 \sin(3(\arg v_a-\arg v_j))\right).
$$

The kernel sets the argument of zero to zero. Paper G uses

$$
 \varepsilon=1/20,\quad g=1/5,\quad k=(1,1.2208964704604097,6.35310346037241),
 \qquad x_F=(1,-\tfrac12-i\tfrac{\sqrt3}2,-\tfrac12+i\tfrac{\sqrt3}2).
$$

In particular $|x_{F,j}|=1$. The well entries are exact terminating decimals. Write the phase strength as $\lambda=\lambda_c+\mu$. Leave $\mu$ free. No calculation of the two statistics below requires it to have any particular value.

| Existing object | Question asked here |
|---|---|
| Pair response $\sin(3\Delta)$ | Which small signed prestage lags maximize its magnitude? |
| Signed areas and total intensity | What is the largest mean squared area relative to squared total intensity? |
| Dependence of the native step on the wells | How much does a symmetric exchange change the output intensity to second order? |
| First-height geometry | When can one scale give those last two statistics as the outer and inner offsets? |

The final question is an additional observation rule, proposed after the original 309 calculation. The geometry does not occur as a parameter in the native update.

## 2. Two sources of a twelfth

### Phase

A single pair attains $+1$ or $-1$ exactly at

$$
 \frac{\Delta}{2\pi}=\pm\frac1{12}+\frac{m}{3},\qquad m\in\mathbb Z.
$$

The nearest extrema have separation $1/6$ turn. The response at either is nonzero. The lag is an input to the phase kick. The kick itself depends on $\lambda$.

There is a reachability theorem behind this identity. With equal unit wells and unit initial amplitudes, both neighbors can simultaneously have prestage lag $+\pi/6$ from site zero **if and only if $g\ne1/3$**, for any onsite coefficient. At the exception all three prestages are the mean. Requiring the two neighboring initial complex values to agree introduces an additional obstruction. See [the constructions](Phase.md) and [Phase.lean](../lean/modules/Phase.lean). These existence results use unit wells, distinct from the unequal Paper G wells.

### Area

Write $I=\sum_j |x_j|^2$, $B=\sum_j x_j^2$ and $C_j=\operatorname{Im}(\overline{x_{j+1}}x_{j+2})$. The existing Gram identity gives

$$
 I^2=|B|^2+4\sum_j C_j^2.
$$

Take the arithmetic mean of the squared signed areas and divide by the square of total intensity. For $I>0$,

$$
 A(x)=\frac{\sum_j C_j^2}{3I^2}
      =\frac{1}{12}\left(1-\frac{|B|^2}{I^2}\right)\le \frac1{12}.
$$

The maximum is attained exactly at $B=0$. At the Fourier entrance each $C_j^2=3/4$ and $I=3$. Even one channel gives $(3/4)/9=1/12$. Neither orientation nor an angle is recovered by squaring. In particular one cannot infer that the actual Fourier prestage torque is maximal. It is zero on the first step.

## 3. A well transfer that recovers one two-hundredth

Keep the input and parameters fixed except for a mean-preserving change in the wells. For any direction $d$ and nonzero scalar $h$, set

$$
 J(k)=I(F_{\varepsilon,g,\lambda,k}(x)),\qquad
 Q_d=\frac{J(k+hd)+J(k-hd)-2J(k)}{2h^2}.
$$

This measures the quadratic coefficient. It is half the directional second derivative. There is no small-step approximation. A well change adds exactly $\varepsilon h d_jx_j$ to $v_j$, and the final rotations preserve magnitudes. Expanding the two squares cancels all linear terms, giving

$$
 Q_d=\varepsilon^2\sum_j d_j^2 |x_j|^2.
$$

Transfer an amount $h$ from one well to another. For $d=(1,-1,0)$ at the Fourier entrance this gives $Q_d=\varepsilon^2(1+1)$. The two contributions are the two channels whose wells changed. More generally sum over the three unordered edges. Each channel occurs twice, so

$$
 R(x)=\frac{Q_{01}+Q_{12}+Q_{20}}{I(x)}
      =2\varepsilon^2=\frac1{200}\quad\text{at }\varepsilon=1/20.
$$

This is independent of the input for $I>0$, of the wells, of $h\ne0$, of $g$, and of the phase strength. At positive onsite coefficient, $R=1/200$ **if and only if** $\varepsilon=1/20$. The model supplied this coefficient in advance. The equation does not derive its value. The probe is a proposed experiment comparing three runs per edge, with a common baseline. It makes no claim of spontaneous well exchange along a trajectory. [Lean proofs](../lean/modules/Native309.lean)

### Which part depends on the ruler?

One transferred unit changes each of two wells by one unit in opposite directions. Measuring instead per squared Euclidean length of the full change vector divides the quadratic coefficient by two. This matters when interpreting the number.

A change of amplitude units $x\mapsto cx,\ k\mapsto c^2k,\ \varepsilon\mapsto\varepsilon/c^2$ for $c>0$ multiplies the entire native orbit by $c$. It fixes $A$, while the original $R$ changes by $c^{-4}$. Measuring $h$ as a fraction of the mean input intensity gives a dimensionless alternative,

$$
 R_{\rm rel}=2(\varepsilon I/3)^2.
$$

It survives this rescaling and agrees with $R$ at every unit-amplitude entrance. The all-input threshold and one-step test below use the original Paper G convention. The fixed-mean version of the threshold applies to $R_{\rm rel}$ on $I=3$ as well. [Scaling proofs](../lean/modules/Calibration.lean)

### A separate check at the real host

Project the real host Jacobian onto zero-sum perturbations. With the source normalization of the diagonal factor, the ratio of the onsite coefficient to graph damping is $\varepsilon/(3g)=1/12$. The magnitude of the mixed coefficient in the two-step expansion is $6\varepsilon g=3/50$. Their product is $2\varepsilon^2$. This is an algebraic cross-check. The same Jacobian admits a different diagonal normalization, and the mixed coefficient is only one part of the two-step expression. [Details](Parameter.md) · [Host.lean](../lean/modules/Host.lean)

## 4. A sharp boundary at 309

For an integer step $K>1$ take the closest factor pair $uv=K+1,\ u\le v$, minimizing $u+v$. The first shared height has outer and inner horizontal offsets

$$
 X=\tfrac K2(K+u+v),\qquad Y=\tfrac K2(v-u).
$$

The case $u=v$ has zero inner offset and cannot match a positive response. Otherwise define a match by the single equation

$$
 A(x)Y=R(x)X.
$$

It contains no target fractions. At Paper G's onsite coefficient, a nonzero state can satisfy this equation **if and only if**

$$
 \boxed{\frac YX=\frac{v-u}{K+u+v}\ \ge\ \frac{3}{50}.}
$$

*Necessity.* The area cannot exceed its ceiling, so $Y/X\ge(1/200)/(1/12)$.

*Sufficiency.* Every $a\in[0,1/12]$ is realizable with all three amplitudes one. Set $d=\sqrt{1-12a}$, $c^2=(1+3d)/4$, $s^2=3(1-d)/4$, and use $x=(1,-c-is,-c+is)$. Then $I=3,\ B=3d,\ A=a$. Choose $a=RX/Y$.

*Equality.* At the boundary, a match occurs precisely when $B=0$. For the Fourier input the boundary is mandatory. The integer equation $50(v-u)=3(K+u+v)$ reduces to $(47-3u)v=53u-3$. Thus $u\le15$. Its two positive ordered candidates are $(10,31)$ and $(15,396)$. The latter loses to $(66,90)$ at the same product. The unique closest case is

$$
 \boxed{K=309,\quad 310\cdot108460=3400\cdot9889=33\,622\,600.}
$$

Here $X=54075,\ Y=3244.5$. Multiplying every horizontal position by $A(x_F)/X$ gives the four marks $-1/12,-1/200,+1/200,+1/12$. Their signs come from reversing each of the two ordered factor pairs.

This is a lower boundary in the **ratio**. The step numbers themselves need not increase with that ratio. At larger ratios other inputs can match. [Earlier geometry](../lean/modules/SRGFourMarks.lean) · [Comparison](../lean/modules/Bridge.lean) · [Attainability](../lean/modules/Threshold.lean)

## 5. Four zeros in a circle of starting phases

Let $t$ denote turns and take $x(t)=(1,-e^{2\pi i t},-e^{-2\pi i t})$. The Fourier entrance is $t=1/6$. The residual for 309 is an exact negative square,

$$
 D(t)=\frac{Y}{X}A(x(t))-R(x(t))
     =-\frac{(1+2\cos(4\pi t))^2}{1800}.
$$

There are exactly four zeros on $0\le t<1$,

$$
 \boxed{t=\tfrac14\pm\tfrac1{12},\qquad t=\tfrac34\pm\tfrac1{12}.}
$$

They are touches without sign change. The angular values are $60^\circ,120^\circ,240^\circ,300^\circ$. Each pair spans $1/6$ turn. This is a precise sense in which the earlier intuition about signed twelfths and four starts works. The roots are phases of a chosen family. The geometric marks are lengths on a horizontal ruler. The proof establishes no unique correspondence between individual roots and individual marks, and $1/200$ here measures a response. These are zeros of a comparison residual, unrelated to zeta zeros. [FourZeros.lean](../lean/modules/FourZeros.lean)

## 6. Three attempts to break the interpretation

**Take one native step.** The Fourier prestage is the input multiplied sitewise by the positive factors $1-3g+\varepsilon(k_j-1)$. All pair kicks vanish. For every $\lambda$, the new area is about $0.07233948797$, hence the required ratio lies strictly between $0.069118$ and $0.069119$. Those bounds force $u\le13$, and none of the thirteen cases admits an integer $v$. There is no matching rectangle even if closeness is dropped. This uses the original response and a fresh application of the same comparison at the new state. [OneTick.lean](../lean/modules/OneTick.lean)

**Change the onsite coefficient.** At the same Fourier entrance every positive aspect ratio $Y/X$ can be fitted by the unique $\varepsilon=\sqrt{Y/(24X)}$. For instance $\varepsilon=1/36$ fits $K=41$ with pair $(6,7)$. The significance of 309 depends on keeping the independently documented coefficient fixed. [Bridge.lean](../lean/modules/Bridge.lean)

**Move the historical offset.** The original M2 trials included $0.005,0.02,0.05$. The analytic continuation and stable-cycle proofs extend a little past $0.005$. Even the same Fourier launch is in the certified region at update 301 and converges along both parities for **every** $|\mu-1/200|\le2^{-1424}$. This interval is extremely narrow and strictly positive. Therefore neither cycle existence, attraction, readout reversal nor the specified launch, even taken together, selects the exact offset. This does not estimate the widest capture interval. [Historical sources](Parameter.md) · [Branch and launch](Endpoint.md) · [Endpoint.lean](../lean/modules/Endpoint.lean) · [Arrival.lean](../lean/modules/Arrival.lean)

## 7. What remains open?

The equality of a transfer statistic and a phase-parameter offset at the nominated model is numerical. No law deriving $\mu=R$ has been established. The strongest next test is to derive an observation rule from an independent conservation, measurement or feedback principle before choosing the model parameters. It would need to account for the normalization, the entrance time and the choice of well transfers. A rule meant to hold on every subsequent step already fails for the comparison studied here.


## Reproduction

Run `python -B replay.py` from this directory using Python 3.11. The [replay](replay.py) uses the standard library. It tests candidate factor pairs, exact intensity identities and floating-point controls. It also samples the phase family. The proof of the full zero set uses the trigonometric identity in section 5. See the [Lean sources](../lean/modules/) for the formal statements.

The later [first-entry proof](../vesica-g/First.md) locates the Fourier launch's **first** visit to the original open box at tick 197. The estimate at tick 301 in section 6 establishes capture and subsequent convergence.
