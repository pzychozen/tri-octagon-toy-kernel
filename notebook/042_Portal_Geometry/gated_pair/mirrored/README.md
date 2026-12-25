# Can two receiving faces supply an orientation reference?

**Yes, under controlled preparation.** Two independently evolving receivers can identify a signed norm perturbation from their current relative phase after 4,096 disconnected updates. A narrower phase experiment works conditionally. The historical phase result remains weak. The important constraint is the accuracy of *relative* preparation.

[Lab guide](../../../TriOcta_Lab/PORTAL_GATE.md) · [Original one-receiver study](../README.md) · [Four-face return](../return/README.md) · [All scores](scores.csv) · [Independent repeat](../holdout.csv)

## What comes from the geometry

Both existing contact cubes have the same vertex indexing. One triangular face has vertices 6, 5, 3. Inversion sends them to 1, 2, 4 on the other tetrahedron. Each mapping is the bit complement on three bits. The opposed faces are perpendicular to the 0–7 diagonal.

Let $n$ be a face's outward normal, $u$ the unit vector from its centroid to its first labelled vertex and $v=n\times u$. Inversion maps the frame to $(-n,-u,v)$. A displacement $xu+yv$ becomes $-xu-yv$, which has local coordinates $(x,-y)$ in the opposing frame. The shared screen instead shows a half-turn. The [mesh test](../../../TriOcta_Lab/tests/portal_gate_checks.mjs) checked both frames over 721 orientations on each cube.

![Opposing outward face coordinates before contact](../../../TriOcta_Lab/PortalGateFaceFrames.png)

Assign one oscillator per vertex in the stated order. To realize the reflection in the complex state, choose a shared bearing $\Phi$ and set $z_{Bj}=e^{2i\Phi}\overline{z_{Aj}}$ at preparation, up to floating-point roundoff. Operationally the two settled receivers get opposite offsets $(\beta,0,-\beta)$ and $(-\beta,0,\beta)$ with $\beta=0.30$ radians. Both collective sums are then pointed at $\Phi$. The mesh supplies the correspondence and an outward-frame convention. The choice of bearing, amplitudes and tilt is experimental. No conjugation or locking is enforced thereafter.

## What was allowed to reach the decoder

Each trial draws a common unknown bearing uniformly on the full circle. Each face has its own 042 state and an accumulator clamped to zero from preparation. A single inner sender broadcasts its bounded norm and proximity to both receivers on the same seven 0.84-scale gate samples used [previously](../METHODS.md). The two faces ordinarily compute the historical gain and spring from their own shell states. Cases 28 and 33 also give both receivers **identical numerical gain and extra spring terms**, copying the first face's applied terms at every write. At the cut the donor and channel disappear. Each receiver advances independently for 4,096 updates.

Write $S_j=\sum_k z_{jk}$. The single input to the rule is

$$
D=\arg(S_A\overline{S_B})=\operatorname{wrap}(\arg S_A-\arg S_B).
$$

A common rotation cancels. In these settled nonzero states, the clamped oscillator map commutes with global rotation and its shell uses norm and clock only. Independent initial bearing errors translate the final angle by $\eta_A-\eta_B$ modulo $2\pi$. Their independent equal Gaussian standard deviations $\sigma$ thus give a relative standard deviation of $\sqrt2\,\sigma$. The primary sweep uses that identity. The independent repeat actually rotates the states before the write. Fresh receiver bearings, their errors, counter residues, donor state, input history, unturned twins and sign-paired differences are all excluded from prediction.

For each protocol and readout lag, 256 calibration pairs set angular decision boundaries. First center angles on the calibration circular mean. Fit constant signs in intervals by maximizing the decrease in squared label residuals. Depth is at most six, both children have at least 12 examples, split gain must exceed six and an angular gap must exceed $2\times10^{-12}$ rad. A balanced leaf or a value within $10^{-12}$ rad of a cut is unresolved. A separate one-cut rule uses the midpoint of class means. Only the center, cuts and signs enter testing. The reader knows the protocol and lag. This is supervised calibration.

Testing uses 512 new preparations with both signs for each. Unresolved cases earn half, so 50% can represent total abstention. The two signs from the same start are dependent. A conservative per-condition 95% Hoeffding half-width for the 512 bounded pair scores is 6.00 percentage points, conditional on calibration. Comparisons over many conditions are exploratory. A second cohort of 512 new starts used the already frozen rules for selected cases. The label control reverses the sign labels in every other pair.

## Results at 4,096

| Sender and preparation | All counters synchronized | All independent | Repeat with independent counters |
|---|---:|---:|---:|
| Historical smoother, phase ±0.025 rad, sender spread ±0.06 | 50.00% | 50.00% | — |
| Clamped sender, phase ±0.025 rad | 50.00% | 50.00% | — |
| Current signed product, phase, spread ±0.06 | 52.34% | 54.44% | — |
| Current signed product, phase, spread ±0.001 | 86.13% | 89.55% | 88.77% |
| Clamped sender, norm ±1% | 100% | 100% | 100% |

The instantaneous test feeds the current bounded signed product to the sender's shell. It changes the experimental sender law. A norm message multiplies all three sender amplitudes by $1\pm0.01$. In the strongest case both receiver and sender accumulators are disabled.

* **Identical delivered terms** gave 810 correct, 214 unresolved and zero wrong for the narrow phase case with independent counters. The repeat gave 794 correct, 230 unresolved and zero wrong. Norm gave 1,024 correct each time. The same scores occurred with each face computing its own gain.
* **One midpoint** gave 50% for the narrow instantaneous phase case with random synchronized or independent counters. The interval rule can separate some counter-dependent clusters from the scalar alone. It never receives the counter. Fixing all starting residues at zero gave 100% for the narrow case.
* **Preparation** matters. With independent counters the clean norm result remained at 100% after a shared 1-rad standard deviation perturbation. Independent errors at $10^{-7}$ and $10^{-6}$ rad gave 96.00% and 56.54%. The narrow phase case gave 74.32% and 51.71% at $10^{-9}$ and $10^{-8}$ rad. The repeat with actual rotations gave 70.12% and 52.29%.
* **Controls** with both faces aligned, with matching tilts or with a blocked link left all trials unresolved in the synchronized tests. Reversing the tilts reversed the signed separation. In the clean synchronized norm case the median positive-minus-negative angle changed from about $-4.90\times10^{-7}$ to $+4.90\times10^{-7}$ rad. A refitted sign convention can read either orientation. These paired gaps are diagnostics only.

## Records

[Starts](starts.json), [scores](scores.csv), [case 6 angles](phases_6.csv), [matched input case 28](phases_28.csv), [norm case 22](phases_22.csv), [matched input case 33](phases_33.csv), [frozen repeat](../holdout.csv), [rules](../../../TriOcta_Lab/web/portal-mirror-data.json) and [source](../../../TriOcta_Lab/web/portal-mirror.js). Each phases file stores all nine lags. Cases 0–23 cross the six sender settings with synchronized, paired B, independent and all-zero initial residues, in that order. Cases 24–28 use the narrow phase protocol and 29–33 the norm protocol. For each block the order is aligned, equal tilt, reversed tilt, blocked and identical delivered terms. The original seed was 42044096 and the independent repeat used 77429013.

The readout succeeds for the studied preparation distribution and finite horizon. Its sensitivity to differential error, the absence of ongoing process noise and the calibrated decision rule limit what we can infer about practical memory. [Reproduction commands](../../../TriOcta_Lab/PORTAL_GATE.md#reproduction).
