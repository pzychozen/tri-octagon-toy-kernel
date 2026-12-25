# First entry at update 41

[EntryTail.uniform](TriOctagon/EntryTail.lean) proves the [Lab's first-entry calculation](../notebook/045_Science_Atlas/CAPTURE_REVIEW.md) directly for the real recurrence. This extension keeps the original [paper and capture proof](TURNING.md) intact. It has no additional claim ID in the paper count.

Start from \((1+i,1+i,1-2i)\). Vary **each of the six real coordinates independently** by any amount in the closed interval \([-10^{-9},10^{-9}]\). Hold all coefficients fixed. For every such entrance \(q\),

$$
F^n(q)\in\mathcal D\quad\Longleftrightarrow\quad n\ge 41.
$$

Here \(\mathcal D\) requires all three moduli in \([0.9,1.1]\) and one ordinary phase interval of width at most \(\pi/12\). The first two mean increments have signed area between 0.01107607 and 0.01107608 throughout the box. The exact unperturbed seed has the narrower [original enclosure](TURNING.md).

## Why the earlier states fail

[FirstEntry.through](TriOctagon/FirstEntry.lean) checks **every** state from 0 through 40. For B and C let \(d=\operatorname{Re}(\bar B C)\), \(v=\operatorname{Im}(\bar B C)\). The strict inequality \(1000v<-268d\) contradicts a common 15° lift by [ConeExclusion.outside](TriOctagon/ConeExclusion.lean). The proof allows arbitrary common lifts across an argument cut.

At 41 all real parts are positive and all three radii are strictly in range. Every pair satisfies \(10000|v|<2679d\). The two rational cutoffs straddle \(\tan(\pi/12)=2-\sqrt3\). [ConeEntry.inside](TriOctagon/ConeEntry.lean) converts the three pairwise inequalities into one ordinary interval. Invariance gives all subsequent admissions.

## How the box stays narrow enough

Expanding the native prestage as several unrelated terms overestimates the width because the same variable occurs more than once. [CloseBox.centered](TriOctagon/CloseBox.lean) rewrites the real cubic about the interval's left endpoint \(a\). With \(c=1+k/10-1/30\),

$$
x\left(c-\frac{x^2+y^2}{10}\right)
=a\left(c-\frac{a^2+y^2}{10}\right)
+(x-a)\left(c-\frac{x^2+ax+a^2+y^2}{10}\right).
$$

The imaginary coordinate uses the same identity with the roles exchanged. The two neighbor terms are added separately. Lean proves this identity and propagates all real inputs in the box through the signed harmonic kick. `FirstEntry.checked` verifies the integer inequalities by kernel reduction.

## Which convergence clock to use

Nine contractions take the width from at most \(\pi/12\) at 41 to below \(1/4\) by 50. [EntryTail.nine](TriOctagon/EntryTail.lean) verifies the constant. This lets the whole box use the published error bound with \(j=n-50\). A single limiting amplitude profile works across the box. The limiting common phase can vary by entrance.

The proof concerns the exact real formulas. It makes no assertion of bitwise agreement with a floating-point application, maximal perturbation size, or stability under changes of coefficients.

Run `lake build TriOctagon.EntryTail` from the Lean directory.
