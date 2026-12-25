# Inner gate and harmonics

[TriOcta Lab](README.md) · [043 cube geometry](CUBE.md) · [Gate derivation and data](../043_Monster_Cube/inner_gate/README.md) · [044 paper and archive review](../044_Cylindrical_Harmonics/README.md) · [Verification](VALIDATION.md#inner-gate-and-harmonics)

Open **Observations → Cube geometry → Inner gate**. The four 044 instruments share the workspace with the inner gate and a separate receiver experiment. They work offline. No run is required. **Export JSON** pauses the display and saves the current settings, measurements and underlying series. The two shells still display one state. The clock never feeds these observations back into TORMENT.

| View | Local URL suffix | Try this |
|---|---|---|
| [Inner gate](HarmonicGate.png) | #cube-gate | At 0.84 compare 28.5°, 30° and 31.5°. Then choose Triple onset and 3 arcs. |
| [Cube modes](HarmonicCubeModes.png) | #cube-modes | Switch between relative size and signed A/B. Advance by 60°. |
| [Rotating rings](HarmonicRings.png) | #rings | Turn a rigid fourth harmonic through 45°. Compare the fixed and moving arrows. |
| [Height & sampling](HarmonicHeight.png) | #ring-sampling | Compare height 1 with 1.10. Test the same radial pattern at five grid densities. |
| [Corridors](HarmonicCorridors.png) | #corridors | Choose height 0.75, grid 92 and seed 200. Change the block supplying the target angles. |
| [Transfer test](HarmonicGateTrial.png) | #gate-trial | Compare a pulse and a continuous input, then set retention to zero. |

## Inner gate

**Panel & lens** shows the finite outer octagon and a magnified pair of arcs on the inner cube. The magnifier follows the two partners at the nearest 30° handoff. The full panel includes any additional contacts. Pink marks the portion beyond the plane. Gold dots mark tangencies. The signed gap chart uses thousandths of the current outer panel width. Its dashed line tracks the largest gap among all 24 flags. Above the continuous opening threshold a gold line measures the strongest remaining arc outside the selected pair. Shading distinguishes intervals with one, two and three active arcs.

In [3D contact](HarmonicGate3D.png) drag to orbit. Choose **Counter-turn**, **Both layers** and **Ease at 30° handoffs** to recover the spin and resize motion. **Turn together** holds relative angle fixed. Jump buttons set the relative angle directly. The same pose and motion settings return through **← Cubes**. The finer scale settings stay in the cube tools, while hundredths synchronize with the Observatory slider.

At 0.84, panel 0 shows −Y flag 2 alone at 28.5°, both 2 and 14 at 30°, then +X flag 14 alone at 31.5°. The two single crossings share the same size and peak gap. [Point samples](HarmonicGateGrid.png) compares grids starting at zero and at half a spacing. A 144-point grid can report six doubles or twelve singles. Either mean equals 1/12. The open fraction changes by a factor of two. The analytic angle and time fractions are independent of these grids.

[Triple onset](../043_Monster_Cube/inner_gate/README.md#three-thresholds-for-the-centered-geometry) sets the exact scale $2(3+\sqrt2)/9$ and angle near 9.23152°. The binary gate is already open. Two additional flags touch at once. **3 arcs · 0.99** holds that angle and increases scale to show [six plane cuts](HarmonicGateTriple.png) on each panel. The inner straight edges stay clear.

For relative turn $\theta$ in degrees the optional ease law is $\theta=p+(30/\pi)\sin(\pi p/30)$ with uniform playback phase $p$. At 0.84, 5.7332% of a rotation corresponds to 33.2658% of eased playback. At 15°/s mean speed, one opening lasts 0.2293 s uniformly or 1.3306 s eased. Those are display times. The fitting rule specifies neither torque nor a natural frequency.

## Cube modes

The upper view samples the axial support function in 720 directions $\psi$ for three normalized outlines. The shell uses the projected mesh vertices. The face-on square uses its four corners. The diagonal projection uses the six off-axis corners. The support is the largest projection on each azimuth, divided by the projected circumradius. The shell turns with its own orientation. The square and diagonal follow the cube. The moving frame compensates each outline's own angle.

The lower chart samples 3,600 uniform relative angles $\theta$. Choose the largest signed gap, binary opening, crossing count, signed A/B contact, size or an individual flag. A and B give opposite signs with zero at edge ties. The export includes orders 3, 4, 6 and 12. The finite angle grid can miss a narrow opening. For a binary gate with six equal windows centered at $30°+60°k$ and angular coverage $D$, direct integration gives

$$
G_0=D,\qquad G_6=-\sin(\pi D)/\pi,\qquad G_{12}=\sin(2\pi D)/(2\pi).
$$

At 0.84 the absolute ratio $|G_{12}/G_6|$ is about 0.98382. This comes from thresholding six narrow windows alone. An order-12 peak cannot by itself identify a square or a common cause. Separate spatial azimuth, relative angle and elapsed time when comparing signals.

## Rotating rings and height controls

The synthetic reference is $G=\exp[-(r^2+z^2)/64]\,(1+c\cos[m(\psi-\theta)]+f\cos4\psi)$ with angles converted to radians. Radial uses $c=f=0$, rigid uses $c=0.35,f=0$, and mixed adds $f=0.24$. Five rings have 360 samples each at radii 6, 8, 10, 12 and 14 times the selected multiplier. The resolution control changes cell spacing, preserving these coordinates and plane offset.

For each ring $w_r$ is its mean gain. The complex coefficient is the weighted mean of $\langle G e^{-im\psi}\rangle_r$ using weights $w_r$. The moving frame multiplies by $e^{im\theta}$. Phase is hidden for magnitudes below $10^{-10}$. Relative amplitude divides by the mean of the five ring means.

A rigid 45° rotation reverses $Z_4$. In the archive the nine pyramid pairs change phase by only 0.055° to 2.352°. **Height & sampling** shows the magnitudes of the complex half-sum and half-difference for each pair. At height 1 these are 4.398 and 0.303. The two measurements cannot uniquely assign their sources. All 17 box rows lack a usable fourth ring harmonic, so the proposed crossover cannot be located from this sweep.

The lower chart tests direct evaluation, nearest cell and bilinear interpolation on a radial reference with true fourth harmonic zero. At the default offset and unit spacing the sampled amplitudes are effectively zero, 0.01071 and 0.0000665. This isolates sampling error on a known field. The historical values come from the supplied archive. No new Laplace solve is implied.

## Corridors

The local archive contains 112,000 lock counts with denominator 2,400. The historical position and heading curves average separate runs for 400 seeds. Integrated lock uses the trapezoidal rule on 14 coupling values. At height 0.75 and grid 104 the mean heading minus position area is +0.000106, while the mean absolute difference is 0.062382.

For the selected seed, the replay freezes the four compatible target angles from one block, then evaluates position and heading on the same three bodies for 800 steps. The viewer shows the union of their ±15° corridors, the per-body lock fractions and the longest uninterrupted streaks. The archived run lengths interleaved bodies. The replay preserves each body's own order. Its seed curve recomputes all 14 couplings on the fixed targets.

The export records the source file, seed block, inferred targets, initial conditions, trajectory, archive and replay. All 8,000 archived zero-coupling lock counts were reproduced. These targets are compatible reconstructions. Their uniqueness is unknown. Different blocks sometimes imply different targets. Close passes can amplify differences at nonzero coupling.

## Transfer test

This independent experiment **imposes** a one-way scalar link. The receiver obeys $y_{k+1}=\rho y_k+L_k m_k+\eta_k$. It has no access to sender labels or the schedule when classifying the sign. There are 64 pairs with opposite messages, a shared random starting angle, initial receiver value and matched uniform noise. Each turn has 720 half-degree samples followed by 240 disconnected steps. The four link schedules are disconnected, always, the exact binary gate sampled at those angles, and the same mask shifted by 30°. The shift preserves total open time exactly.

With pulses, the message is nonzero only within 3° of each handoff. With pulses off it is continuous until disconnection. During uses the sign of the average receiver value over the entire turn. The second measure uses the sign at step 780. Ties count half. The separation is the paired mean $y_+-y_-$ at that step. Plots show the first pair and tables cover the batch.

At 0.84 with seed 42, retention 0.98 and noise amplitude 0.15, the aligned gate retained 94.53% sign accuracy 60 steps after cutoff. The shifted gate scored 50% because it missed every pulse. Continuous input raised the shifted score to 86.72%. Setting retention to zero returned all four scores to 50% after cutoff. This demonstrates the role of the injected input and chosen retention. It provides no evidence for spontaneous communication or native memory in the two shells.

[Reproducible batches](../043_Monster_Cube/inner_gate/results.json) · [Receiver code](web/gate-trial.js) · [Geometry code](web/inner-gate.js) · [Observer calculations](web/harmonic-math.js)
