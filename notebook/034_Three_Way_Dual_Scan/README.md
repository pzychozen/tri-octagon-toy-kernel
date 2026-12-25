# 034 · What moves when the radius stays fixed?

[Notebook](../START_HERE.md) · [Three-way test, 19 January 2026](Three_way_test_model.pdf) · [Original scan](threeway_dual_scan.py) · [Original runs](log_runs.zip) · [Derivations and paper notes](checks.md) · [Comparison table](phase_scan.csv)

**The minus lock moves along the circle. Its angle can be recovered from two slopes already present in the logs.** Section 7.2 of the paper asks whether phase might reveal something that radial drift misses. The clearest example is the first B-only control. The minus lock moves 0.9301° clockwise even though its radius stays exactly one and its own stiffness stays constant. The slope at the real plus lock changes.

![The two conventions differ by a quarter-turn. The control angles move in opposite directions.](lock_angles.png)

The dashed rectangles connect the four solutions in each convention to show the rotation. Each point is an algebraic intersection of f, its reciprocal and the level −1. The lines on the right follow changes in parameters. No iteration in time is implied.

## Which angle did the experiment measure?

[Equation 1 on page 3](Three_way_test_model.pdf#page=3) uses +Bx² in both polynomials. Both numerical backends use −Bx². Exactly **f_scan(x) = f_paper(ix)**. Rotating all four minus locks through 90° maps one set into the other. The point at 24.4894° goes to 114.4894°. The first-quadrant representative of the rotated set is at 65.5106°.

The distinction matters for the plus lock. The scan samples x = ±1, which correspond to ±i in the printed formula. At (π, e) the real plus stiffness is 6.01862 in the scan and 1.24876 in the paper. The logs agree with the scan. The following comparison keeps its convention.

| Parameters | First-quadrant minus angle | Radius | Real plus stiffness | Minus stiffness |
| --- | ---: | ---: | ---: | ---: |
| π, e | 24.489435° | 1 | 6.018623 | 7.735538 |
| π, e + 0.1 | 23.559316° | 1 | 6.473438 | 7.735538 |
| π + 0.1, e − 0.1 | 25.940841° | 1 | 5.523508 | 7.568891 |

For A > 1 and |B| < A + 1, let θ be the first-quadrant angle and S the magnitude of the derivative at a lock. The two ways to read θ are

    cos(2θ) = B/(A + 1)
    sin²(θ) = 8/(S₊ S₋)           S₊ measured at x = 1 or −1

I derived the second identity for this review. It explains why the B-only experiment needs both branch readings. The minus slope fixes A, and the product fixes the angle. The signs of the coordinates still require a choice of quadrant.

**Archive check.** I compared the angle from the logged slopes with the angle from the logged roots, folding each into the first quadrant. The largest discrepancy was 4.45 × 10⁻¹⁶ radians or less across 663,360 comparisons, counting both sides and both members of each pair. These checks evaluate the internal consistency of the same experiment. They cannot resolve changes smaller than the precision of its saved coordinates.

## A setting the clock can already show

Set [Flow lab → Modes](../TriOcta_Lab/FLOW_LAB.md#3-modes) to **Memory ρ = 0** and **Gain γ = −1**. Use the number field for Mode a. Leave the initial state at (1, 0).

| Convention | Mode a | Argument of upper eigenvalue | Spectral radius |
| --- | ---: | ---: | ---: |
| Archived scan | 1.312674642738189 | 48.978869° | 1 |
| Printed formula | −1.312674642738189 | 131.021131° | 1 |

The two eigenvalues are the **squares of the minus locks**. Opposite x values give the same square. Changing the convention multiplies each square by −1. If the upper eigenvalue is selected each time, its angle changes to the supplement. The app should display **Complex pair · Unit boundary**. The **Edge** control instead asks for a repeated eigenvalue, a different condition.

The clock's state plot can still stretch into an ellipse. The quantity that stays constant along this particular orbit is X² + M² − aXM. I checked the six combinations of sign and parameter pair above in the existing [Flow lab equations](../TriOcta_Lab/web/flow-math.js). This is an exact correspondence between two polynomials using a chosen linear control. It gives no reason to treat the historical scan as TORMENT evolution.

## What I would add

One optional **Reciprocal locks** view in Flow lab could let the user move A and B, rotate between paper and scan conventions and square the four points into two modal eigenvalues. I would put angular change beside radial drift, with an independent prediction from the two stiffnesses. The B-only control makes a good opening demonstration. The boundary where a numerator and denominator vanish together should appear as an excluded point.

The [precision notes](checks.md#reading-the-archive) explain why the displayed threshold depends on the numeric method. The [table](phase_scan.csv) keeps archived and derived columns separate for both deterministic scans through k = 1000. Import tiny values as text to preserve their exponents. The original files, lab, kernel and accepted reference remain unchanged.
