# Flow lab

[Launch TriOcta Lab](Start%20Lab.cmd) · [Research review 033](../033_Quantum_Postulates_and_Modal_Stability/README.md) · [Derivations and corrections](../033_Quantum_Postulates_and_Modal_Stability/checks.md) · [Validation](VALIDATION.md)

## Start with seed 24

1. Open **Flow lab → Interference**. The default is sample 1998 from the SIMS reference at g = 0.6668, ε = 0.0002. The next sample completes the pair.
2. Move **Retain η** between **Separate** and **Original**. At x = 1.5 the filtered power moves from 37.687% toward 7.942% at the cursor. The observed average of the two samples is 37.702%. At x = 1 each face stays fixed as η changes. The lower plot fits its scale to the visible window. Choose **Faces at x = 1 · full** for a zero-to-one scale.
3. Change **Separate** to **Three channels** and reduce η to zero. Each face now reads ⅓. Restore **Common / transverse**.
4. Press **Last v ≥ 0.8**, then **Matrix**. At sample 1006 the common share is very close to half. At η = 0 the matrix retains the relationship between T1 and T2 while the common-to-transverse entries vanish. Use **Compare filtered with → Two-sample mean** to test the full matrix.
5. Open any seed in [SIMS](SIMS.md) and choose **Open in Flow lab** to bring over its current sample. Alternatively select **Observatory · loaded run** in Flow lab to inspect the currently loaded trajectory. The original playback and run library are unchanged.

![Power at both positions](Flow.png)

### 1. Interference

A finite nonzero triad gives a normalized copy u = Ω/‖Ω‖. The observer separately records log₁₀ of the original total intensity. Let P project onto the common direction (1,1,1), Q = I − P and D = u u†. The default filter is

    Dη = P D P + Q D Q + η (P D Q + Q D P).

The alternative filter is ηD + (1 − η) diag(D) in the original channel basis. It removes interference between all three channels at η = 0. The filter choice and the display coordinates are independent.

For the isolated graph step at g = ⅔, R = P − Q and (D + R D R†)/2 equals D₀ of the sector filter. The lab compares that exact control with a pair from the full recurrence. Each pair at j uses equal weights for the normalized projectors at j and j+1. At 550 nm and y = 0 the single-sample sector prediction for x = 1.5 is (4 p₁ + 6 I − c)/9. Here p₁ is channel 1 share, I is original face power and c is center power. **Mean minus filtered** shows that difference over time. The chart uses fractions and the readout uses percentage points.

The reference presets open seeds 24, 62 and 308. A handoff from SIMS also works for custom sweeps. Reference and SIMS histories use the replay’s two quadratures. Observatory uses the recorded magnitudes and phases over its available history. Invalid or zero triads produce gaps. The final sample and any missing neighbor have no pair.

### 2. Matrix

![Original and filtered sector matrices](FlowMatrix.png)

The real and imaginary parts of each entry are stacked. Brightness follows magnitude. Sector coordinates use C = (1,1,1)/√3, T1 = (2,−1,−1)/√6 and T2 = (0,1,−1)/√2. Purity is Tr(D²). For the sector filter it equals c² + (1 − c)² + 2η² c(1 − c). Its minimum at complete separation is ½ for equal sector weights. **Matrix distance** is the Frobenius norm of the difference from the adjacent mean. Equal detector readings need not imply equal matrices.

The three-by-three matrix is an observation of a normalized complex triad. These comparisons do not establish quantum measurement, an environmental coupling or physical decoherence.

### 3. Modes

![Modal history and eigenvalues](FlowModes.png)

This independent experiment applies the linearization of the January memory recursion for 60 updates. Choose a real spatial eigenvalue a, the memory retention ρ, coupling γ and starting state (x,m). Both right sides use the previous sample.

    x′ = a x + γ m
    m′ = (1 − ρ)x + ρm
    Δ = (a − ρ)² + 4γ(1 − ρ)

Try **Decaying spiral**, **Repeated root**, then **Golden flip**. The circle beside the phase portrait on larger screens is the unit circle in the multiplier plane. A real negative multiplier can flip sign. For a complex pair, the loss per radian is −log(radius) divided by the principal argument. At the repeated unit boundary the coupled memory can produce polynomial growth. Stability classifications use a tolerance of 10⁻¹² around radius one. They concern this linear system. They give no global claim about the nonlinear compression or TORMENT.

**Golden flip** sets a = −½, ρ = ½, γ = φ/2. Choose **Start** and step forward twice. The resulting vector equals the initial vector times (φ/2)² ≈ 0.654508. Zero trace gives the scalar two-step map. The imposed closure fixes its magnitude.

### 4. Dual time

![An isotropic contracting spiral](FlowDual.png)

The plane starts at (1,0) with scalar curvature λ and a positive 90° generator J. The two rates b and d define t = bh, τ = dh. The 181 displayed samples cover 0 ≤ h ≤ 2π. The angle is λt and the radius is exp(λτ). Compare **Transport only**, **Selection only**, **Mixed flow** and **Golden slope**. **Reverse λ** changes both the rotation direction and the sign of the exponent.

For b > 0 and λ ≠ 0 the amplitude factor per turn is exp(2π sign(λ) d/b). The slope is undefined at b = 0. These dimensionless coordinates belong to the isotropic linear example. The construction assumes no physical clock or extra native rotation.

### 5. φ closure

![Memory gain comparison](FlowClosure.png)

**Compare closures** keeps the current inputs. Choose **Memory** to compare identical initial conditions under the chosen gain, the real-to-complex boundary γ = −(a − ρ)²/[4(1 − ρ)] and the imposed golden gain γ = φ(1 − ρ). The latter always gives real roots. The exact strict stability interval in a appears beside the plot. At ρ ≤ φ⁻³ that interval is empty.

**Dual time** compares the chosen slope to φ at fixed transport rate and curvature. At λ = −1 the golden ray leaves exp(−2πφ) ≈ 0.00003844 of the initial amplitude after a turn. The golden settings in the two models are distinct hypotheses. Neither determines native coefficients. The memory boundary comes from the modal discriminant and need not be a stability boundary.

## Reciprocal locks

[Notebook 034](../034_Three_Way_Dual_Scan/README.md) · [Derivations](../034_Three_Way_Dual_Scan/checks.md) · [Checks](VALIDATION.md#reciprocal-locks)

![The scan convention and its squared roots](FlowLocks.png)

**Flow lab → Reciprocal locks** opens at A = π, B = e, δ = 0.100. You can also append `#locks` to the running lab address and load it in a new tab. Play advances the control δ in 101 positions from 0 to 0.100. This is an independent parameter sweep. It does not read or update TORMENT, the displayed shells or the run library.

1. **Quarter-turn.** Choose **Baseline**, then click either dial or select [Paper](FlowPaper.png). The four solutions of f(x) = −1 turn by 90°. Their squares turn by 180°. Color follows each opposite pair. Purple diamonds show the other convention. Only the endpoints of the turn correspond to the two formulas. The readout always selects the first-quadrant representative, which can change color. At baseline it moves from 24.48943° to 65.51057°.
2. **Angular and radial change.** Switch to Scan. Under **B only**, move from baseline to δ = 0.100. The angle falls to 23.55932°. **Antisymmetric** raises it to 25.94084°. Use **Compare → Radial drift** to see why both paths give zero at these parameters. The angle chart uses control minus baseline. The drift chart shows the distance of each radius from 1.
3. **[Angle from stiffness](FlowEstimate.png).** Compare the root angle with arcsin √(8/(S₊ S₋)). Toggle a legend item to separate the overlapping traces. For the original Scan parameters, the three **Saved controls** buttons use the archived natural log slopes to give a third reading. Choose [Fixed ratio](FlowFixed.png) to hold B/(A + 1) constant while A increases by δ. The two stiffnesses now move in opposite directions and the angle stays fixed to rounding precision. This third path is a notebook control.
4. **Squaring the locks.** Select **Open in Modes** to copy the current a, ρ = 0, γ = −1 and starting state (1, 0) to Modes. This replaces the current custom mode inputs. The mode slider expands as needed for a transferred value. The two multipliers match the squares on the right dial. Reopen Reciprocal locks to return to the sweep.

### Where the circle splits

Choose **Cross the unit circle**. This preset sets A = π and B = π + 1 − 0.05. At δ = 0.050 the candidate minus roots give [0/0](FlowExcluded.png). The app leaves a gap and blocks the modal transfer. Step left for four unit roots or right for [two reciprocal radii](FlowSplit.png). The dashed rings show unit radius on the rescaled dials.

In Scan the common middle term is −Bx² and q = B/(A + 1). In Paper both signs reverse. With z = x² the minus equation is z² − 2qz + 1 = 0. The modal trace is 2q and the determinant is one. For |q| < 1, θ = ½ arccos q. Outside this region the roots lie on the real or imaginary axis and the unit-circle slope estimate is unavailable. The app treats ||q| − 1| ≤ 16 times binary64 machine epsilon as the excluded boundary. S₊ uses the real plus anchor x = 1. S₋ uses the outer minus pair when the radii split.

**Lock CSV.** Export includes both baseline and control coefficients, the selected path, the convention, the four complex roots, both squares, angle and drift measurements, stiffnesses, reconstruction errors and the transferred mode coefficient. The other two angular paths are included for comparison. Missing values are blank. Angles are in degrees and reconstruction errors in radians. The two historical log columns and their estimate are filled only for matching original controls. For the original high-precision exponent scans, see the [separate archive comparison](../034_Three_Way_Dual_Scan/phase_scan.csv).

## Controls and CSV

Play, step, scrub or click the curves. Select a legend entry to isolate it and repeat to restore all lines. **Reset view** restores the model defaults or the current recording’s starting cursor and filter. Model settings are held in the current browser session. **CSV ↓** exports the entire selected experiment including parameters and sample indices. It creates no run in the library.

In optical exports, power and selected refer to x = 1.5. A and B are the raw x = 1 faces. Missing entries are blank. Matrix exports add complex entries for original, filtered and pair matrices in the displayed basis. Suffixes give one-based row and column followed by re or im. In memory exports m denotes the memory coordinate. In dual-time exports m denotes the second plane coordinate y. The closure export includes each comparison curve.
