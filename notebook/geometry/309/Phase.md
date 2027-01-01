# Where the native map produces a twelfth of a turn

**A twelfth is the smallest positive phase lag giving maximal positive pair response.** The lag is measured after the simultaneous prestage, before the phase kick. The sign reverses on exchanging the two sites. Neither the size of the applied kick nor the time for an orbit to return is fixed by this fact.

## The exact lag and a sharp threshold

In `lean/TriOctagon/Native.lean` (definitions of `pair`, `kick`, `pre`, `step`), a pair contributes $\sin(3\delta)$ for $\delta=\arg v_b-\arg v_a$. Thus the full extremal sets in turns are

$$
\sin(3\delta)=\pm1 \iff \frac{\delta}{2\pi}=\pm\frac1{12}+\frac{k}{3},\quad k\in\mathbb Z
$$

with the same sign on both sides. The two extrema nearest zero are $1/6$ turn apart. The third harmonic is a premise of this model.

To test whether such a lag can actually occur, take the three-site system with wells $1$ and unit initial amplitudes. Try the two-equal-site family

$$
x(t)=\frac{(1-it,1+it,1+it)}{\sqrt{1+t^2}}.
$$

The onsite term vanishes for every $\varepsilon$. The prestage has the same positive denominator and numerators $1+i(4g-1)t$ and twice $1+i(1-2g)t$. All real parts are positive. The lag and the vector of phase increments are

$$
\delta_g(t)=\arctan((1-2g)t)-\arctan((4g-1)t),\qquad
\lambda\sin(3\delta_g(t))(2,-1,-1).
$$

**Sharp result in this family.** For every real $g$, some $t$ gives $\delta_g(t)=\pi/6$ iff $g\le 2/7$ or $g\ge 2/5$. This is also exactly when site 0 can achieve the upper bound $2$ at strength $1$. Replacing $t$ by $-t$ reverses the lag and the kicks.

For necessity put $B=(1-2g)(4g-1)$. The angle equation implies

$$
\sqrt3(2-6g)t=1+Bt^2,\qquad (Bt^2-1)^2=4(7g-2)(5g-2)t^2.
$$

The right side of the second equation would be negative in the excluded interval for any nonzero $t$. There both arctangents have the same sign, so $|\delta|<\pi/2$ and no other positive-maximum branch can intervene. For sufficiency start at $t=0$ and use continuity out to $7/\sqrt3$ on the low side or $-\sqrt3/(4g-1)$ on the high side. At the boundaries the squares of the required parameters are respectively $49/3$ and $25/3$.

The historical value $g=1/5$ lies in the reachable range. Here $\delta=\arctan(3t/5)+\arctan(t/5)$. The positive root $t=5(\sqrt{15}-2\sqrt3)/3$ gives $\pi/6$ by the tangent sum, with $1-3t^2/25>0$. The Lean proof uses existence by continuity, independently of that explicit root.

## Why the two-equal-site qualification matters

**Two constructions, both checked in Lean.** Allowing arbitrary unit seeds at wells $1$, the unit-strength maximum at site 0 is attainable for every $g\ne1/3$. This concerns the maximum over all branches, without imposing the nearest lag for each neighbor.

Only $2/7<g<2/5$ remains. At $g=1/3$ the prestage averages the three sites, so all pair responses vanish. Otherwise put $r=g/(1-2g)>0$. Choose $0<s<1$ with

$$
(1-s^2)^2-(rs)^2(s^2+\sqrt3rs)=0,
$$

which exists by the opposite signs at 0 and 1. Set $t=(1-s^2)/(rs)>0$. Then $1-s^2=rst$ and $t^2-s^2=\sqrt3rs$. Target the triple

$$
v=(1,s(-\sqrt3+i)/2,-it),\qquad w_j=v_j-g\sum_k v_k.
$$

Direct expansion gives

$$
|w_0|^2-|w_1|^2=(1-2g)(1-s^2)-gst=0,\qquad
|w_0|^2-|w_2|^2=(1-2g)(1-t^2)+\sqrt3gs-gst=0.
$$

The common norm $C$ is positive since $v$ is nonconstant. The unit seed $x=w/C$ gives prestage $(1-3g)v/C$. A common nonzero factor preserves the pair responses, and the two target lags $5\pi/6$ and $-\pi/2$ both give $+1$.

## Both neighbors can realize the nearest twelfth

There is a stronger result. For unrestricted unit initial phases, the prestage can realize **two simultaneous lags of exactly** $\pi/6$ from site 0 iff $g\ne1/3$. The first family already suffices outside its forbidden interval.

Inside that interval $r=g/(1-2g)>2/3$. Instead of two different branches use the target

$$
v=(1,s e^{i\pi/6},t e^{i\pi/6}),\qquad
s+t=\sqrt3 r,\quad st=\frac{3r^2-1}{1+2r}.
$$

These are positive real lengths. Their sum and product are positive, and the discriminant is

$$
3r^2-4st=\frac{(r-1)^2(6r+3)+1}{1+2r}>0.
$$

In particular they are unequal. With the same inverse construction as before,

$$
|w_0|^2-|w_1|^2=(1-2g)\bigl(1-s^2-\sqrt3 rt+2rst\bigr)=0
$$

because $1-s^2-\sqrt3 rt+2rst = 1-(s+t)^2+(1+2r)st$. The other difference follows by interchanging $s,t$. Normalizing the initial seed and reversing its common sign if necessary produces a **positive** real multiple of $v$ after the prestage. Both neighboring principal phase differences are exactly $\pi/6$, with no wrapping. Thus the reachability obstruction in the two-equal-site family depends on requiring the neighbors to agree as complex values. Their phases alone can agree while their amplitudes differ.

## A different twelfth in Paper F

Paper F, `papers/PAPER_F/PAPER_F_PUBLICATION_v0.2.md`, §§2, 5–7, uses an intrinsic transverse seed angle $\phi$, with $q=u\cos\phi+v\sin\phi$ and initial state $e+ihq$. Its zero-phase one-step signed drift contains $\sqrt3\,\varepsilon^2h^5\sin(6\phi)/36$. The angular factor vanishes at $\phi=2\pi k/12$, twelve directions or six projective axes. For a common numerical angle, $\sin(6\phi)=0$ iff $\sin(3\phi)=0$ or $|\sin(3\phi)|=1$. This alternation is exact. Identifying the transverse coordinate with a pair's prestage phase lag would require a separate argument. No twelve-step motion, arithmetic identity, or selection of 309 follows.

## Formal scope

[Phase.lean](../lean/modules/Phase.lean) proves the pair extrema, the two trigonometric statements about the grid, the normalized family and prestage, both sharp thresholds and boundary values, the signed historical kicks, and both asymmetric constructions. The unrestricted equivalences are named `all_unit_reach` and `twin_reach`. It does not formalize the explicit positive root or rederive Paper F's drift coefficient.
