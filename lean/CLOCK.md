# Continuous clocks and transverse roots

The [Phase Bridge III accepted results](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research/phase_bridge_III/PHASE_BRIDGE_III_ACCEPTED_RESULTS.md) and the [Lab's two phase bridges](../notebook/045_Science_Atlas/RESEARCH.md#4-two-phase-bridges) give the premises. These are continuous comparison models.

## A return in the phase cover

[Clock.lean](TriOctagon/Clock.lean) uses $v(r)=1+\kappa r$ and allows any drive $s$ with a supplied primitive $U$. In the Lab $s(\phi)=\sin(E_0+A\sin\phi)$. On a solution with $r<1$,

$$
\dot r=\nu(1-r)s(\phi),\qquad \dot\phi=v(r),\qquad
F(r)=-(1+\kappa)\log(1-r)-\kappa r.
$$

Lean derives $F'=v/(1-r)$ and proves that $Q=F(r)-\nu U(\phi)$ is constant on each supplied solution interval. The mean value theorem gives the exact finite translation $F(r_b)-F(r_a)=\nu[U(\phi_b)-U(\phi_a)]$. For $\kappa\ge0$ and nonnegative endpoints below one, $r_b=r_a$ exactly when this change vanishes. For a completed turn substitute an angular change of $2\pi$. The solution, primitive and interval are hypotheses. This proof leaves open whether a trajectory exits before completing a turn and how a quadrature estimates the drift.

The separate `shear_roots` calculation factors $(z-1)^2-b\delta$ over the complex numbers. A supplied square root $w^2=b\delta$ gives $1\pm w$. This explains the algebra of the sensitivity test even for a negative real product.

## A stability criterion with explicit inputs

[Stability.lean](TriOctagon/Stability.lean) starts at the transverse polynomial from §§4–5,

$$
p(z)=(z^2-\tau z+D)^2+j^2,\qquad j=3gc/2.
$$

Here $c=r^2\varpi'(I_*)$. For the affine local clock the slope is $\alpha$. For a root $z=x+iy$, direct factorization gives

$$
y^2=x^2-\tau x+D,\qquad
j^2-\tau^2D=x(x-\tau)\big((2x-\tau)^2+4D\big).
$$

Lean proves root existence and the partner symmetry $z\mapsto\tau-z$. With $\tau<0$ and $D>0$ it proves both directions of each criterion.

| Condition | Exact conclusion |
| --- | --- |
| $j^2<\tau^2D$ | Every transverse root has negative real part. |
| $j^2=\tau^2D$ | A transverse root has zero real part. |
| $j^2>\tau^2D$ | Some transverse root has positive real part. |

For the supplied $\epsilon=g=K=1$, $k=6$ block, $\tau=-12$, $D=63/2$ and $j=9\alpha/2$. The stable interval is $|\alpha|<4\sqrt{14}$. A root on the imaginary axis has $|\operatorname{Im}z|=3\sqrt{14}/2$. Deriving the transverse polynomial from the vector field, treating the remaining directions and classifying any nonlinear bifurcation remain separate tasks.
