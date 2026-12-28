# The geometry of a stack collision

[Open the Lab guide](../notebook/TriOcta_Lab/STACK.md) · [Implementation](../notebook/TriOcta_Lab/web/return-draw.js) · [Proof index](THEOREMS.md)

The Lab puts copies of a recorded flight on a grid. It tests moving spheres on different layers for contact and draws their deflections. The following four results explain what the geometry permits, what the contact filter accepts and how each kick ends. The proofs use real arithmetic. The flight ledger stays unchanged.

## Where the layers can meet

[StackGrid](TriOctagon/StackGrid.lean) centers the coordinate with index $i$ at $(i-(n-1)/2)d$. Reversing the index negates the coordinate. All coordinates on each axis sum to zero. With positive pitches, a complete $3\times3\times3$ grid gives 27 centers and nine projected sites in each of the side and axial views. Three centers share each site. The combination of those two views determines the center.

For untilted unit copies let $r=(1/2+\sqrt{1/2})/3$ be the guide tube radius, $s$ the seed radius and $d_z$ the level spacing. A sufficient condition for strict vertical clearance is $s<d_z/2-r$. At $d_z=1.11$ and $s=0.10$, the theorem **guide_clearance** gives more than 0.105 units of vertical separation between sphere surfaces on different levels. It uses the undisturbed cosine guide. At $d_z=0.73$ the vertical envelopes overlap. Simultaneous arrival at the same location still depends on timing.

## Which contact comes first

[StackContact](TriOctagon/StackContact.lean) follows the relative displacement $p+uv$ for one pair of straight chords, $0\le u\le1$. Let $D$ be the seed diameter and set

$$
m=v\cdot v,\quad q=p\cdot v,\quad h=p\cdot p-D^2,\quad \Delta=q^2-mh.
$$

Squared separation minus squared diameter is $mu^2+2qu+h$. At a strict approach $q+mu<0$. For positive $m$, the exact criterion **entry_iff** requires $q<0$, $\Delta>0$ and entry no later than the chord endpoint. An approaching initial overlap is treated as an immediate contact. For $h>0$ the entry time can be evaluated as

$$
u=\frac{h}{-q+\sqrt{\Delta}}.
$$

The quotient avoids subtracting close numbers near the start of a chord. The earlier part of the chord has positive clearance. A tangent has no strict approach at contact.

**A limit of the implementation.** The Lab suppresses near tangencies using a relative threshold. For $p=(-1,1,0)$, $v=(2,0,0)$ and $D=1+10^{-15}$, **grazing_filter** proves that the exact event exists and falls inside the suppressed band even before floating-point rounding. The [contact test](../notebook/TriOcta_Lab/tests/impact-math.mjs) checks this case and a resolvable crossing. The separate **clipped** result bounds the residual squared clearance when an entry just beyond the endpoint is clamped.

## What the impact preserves

[StackImpulse](TriOctagon/StackImpulse.lean) uses the unnormalized separation $n\ne0$ from B to A, velocities $a,b$ in substep units and restitution $e$. Apply opposite velocity increments $Jn,-Jn$ with

$$
J=-\frac{(1+e)\langle n,a-b\rangle}{2\|n\|^2}.
$$

Total momentum and tangential components are preserved. The relative normal component changes sign and scales by $e$. For equal unit masses and closing speed $c=-\langle n,a-b\rangle/\|n\|$, the kinetic energy lost at this instant is

$$
E_{\mathrm{before}}-E_{\mathrm{after}}=\frac{1-e^2}{4}c^2.
$$

At $e=1$ the impact is elastic. For $0\le e<1$ and strict approach, the loss is positive. Conversion from chord increments to per-tick velocity multiplies speeds by the substep rate and energy by its square.

## Where the deflection peaks

[StackGuide](TriOctagon/StackGuide.lean) treats the later return as a prescribed displacement. A single velocity change $\Delta v$ contributes $\Delta v\,w(a)$ at age $a$ during lifetime $H>0$. The identity

$$
w(a)=a(1-a/H)^2,\qquad
\frac{4H}{27}-w(a)=\frac{(3a-H)^2(4H-3a)}{27H^2}
$$

makes the maximum visible. It occurs at exactly $H/3$ and equals $4H/27$. The cap of 3.5 ticks limits a single kick to a displacement of at most $14\|\Delta v\|/27$. The multiplier vanishes at either endpoint, with a double zero on return. Overlapping kicks may add. A sampled display can miss the continuous maximum.

## Scope of verification

The named results cover the specified mathematical models. They do not certify floating-point execution, browser rendering, multi-contact ordering, the error of chord sampling relative to curved trajectories, or energy conservation during the guided return. Recorded contact counts belong to the replay tests. Run the repository’s Lean verifier and the [Lab tests](../notebook/TriOcta_Lab/STACK.md#checks) separately.
