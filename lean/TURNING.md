# A mean that turns and then settles

[Original witness](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/COLLECTIVE_TURNING_AND_COHERENT_RELAXATION/v0.1/main.tex#L159) · [Increment table](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/COLLECTIVE_TURNING_AND_COHERENT_RELAXATION/v0.1/tables/increments.tex) · [Capture companion](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_TURNING_CAPTURE_COMPANION/publication/v0.1/main.tex#L96) · [Earlier Lab review](../notebook/045_Science_Atlas/CAPTURE_REVIEW.md)

For \(\Omega_0=(1+i,1+i,1-2i)\), the mean starts at \(1\). Keep \(\varepsilon=1/10,\ g=1/60,\ \lambda=1/300\) and \(k=(999/1000,1,1001/1000)\) throughout. [TurnTail.original](TriOctagon/TurnTail.lean) links the early turn to the nonvanishing prestages, strict admission at update 50 and quantitative convergence. Run `lake build TriOctagon.TurnTail` in the Lean directory.

The [first-entry extension](FIRST_ENTRY.md) separately verifies update 41 on the full Lab perturbation box.

## TURN-01 · What actually moves?

Write \(\Delta_n=m_{n+1}-m_n\) for the complex mean increment. [Turning.bounds](TriOctagon/Turning.lean) proves these closed intervals, with terminating decimals read as rationals.

| Observable | Lower | Upper |
|---|---:|---:|
| Real part of \(\Delta_0\) | −0.2031076834 | −0.2031076833 |
| Imaginary part of \(\Delta_0\) | 0.2003797848 | 0.2003797849 |
| Real part of \(\Delta_1\) | −0.0463219019 | −0.0463219018 |
| Imaginary part of \(\Delta_1\) | −0.0088332477 | −0.0088332476 |
| \(\operatorname{Im}(\overline{\Delta_0}\Delta_1)\) | 0.0110760731 | 0.0110760732 |

The last line is an oriented area. Its sign rules out collinear increments. The squared A-to-C magnitude ratio changes from \(2/5\) to \(153215002/157056005\) in the first update. A rigid common phase rotation would preserve it.

## TC-01 · From the seed to the coherent domain

The checker constructs its own boxes from the seed. It does not import rounded trajectories or assume the source certificate is sound.

1. [Boxes](TriOctagon/Boxes.lean) encloses real arithmetic with signed integer endpoints scaled by \(10^{30}\). Products use all four corners and division rounds outward. [InverseRoot](TriOctagon/InverseRoot.lean) uses an integer square root and proves its two inequalities.
2. [Enclose](TriOctagon/Enclose.lean) implements the prestage simultaneously for all three sites. It recovers the sine of each relative angle as the determinant of the normalized real and imaginary coordinates. The triple-angle identity gives the actual harmonic-three kick. With this coefficient the kick magnitude is at most \(1/150\).
3. [SmallRotor](TriOctagon/SmallRotor.lean) bounds the degree-seven sine and degree-six cosine remainders. The arithmetic widens each result by \(10^{-22}\) in addition to its rounding error. This is an independent choice of precision and polynomial degree.
4. [Turning](TriOctagon/Turning.lean) proves enclosure by induction. Every prestage must pass the squared lower test \(7569/10000\) before the normalized-pair argument applies. Lean checks the finite predicates by `decide +kernel`. The early test and the 50-step test use the same recurrence and initial row.
5. [Capture](TriOctagon/Capture.lean) checks all 150 magnitudes and the terminal inequalities. For every component \(z\) at update 50, \(0.9<|z|<1.1\) and \(w=(987395-158274i)z\) satisfies \(\operatorname{Re}w>8|\operatorname{Im}w|\). [StrictCone](TriOctagon/StrictCone.lean) undoes that reference rotation in a single ordinary lift to obtain angular width below \(2\arctan(1/8)<1/4<\pi/12\).

## TC-02 and TC-03 · How long does the result persist?

[TailEstimate](TriOctagon/TailEstimate.lean) projects the two neighbors onto the central site's direction. For an admitted arc of width \(D\), the one-step discrepancy between the updated amplitudes and the aligned map is at most \(11D^2/600\). Iteration with the amplitude contraction and nested phase intervals gives the paper's bound. With \(\beta=8571/10000\), \(c=1-3\sqrt2/200\), and \(j=n-50\ge0\),

$$
\left\|\Omega_{50+j}-e^{i\theta_\infty}r_*\right\|_\infty
\le \tfrac15\beta^j+\tfrac{107701}{12800000}
\frac{c^{2j}-\beta^j}{c^2-\beta}+\tfrac{11}{40}c^j .
$$

[TurnOpen](TriOctagon/TurnOpen.lean) proves continuity on the nonzero prestages without requiring a continuous principal argument across its cut. [TurnTail.neighborhood](TriOctagon/TurnTail.lean) supplies an open set about the seed with signed turn above \(1/100\), interior admission at update 50 and convergence to the same amplitude profile in the stated cube. Each entrance may have its own limiting phase. The theorem keeps the coefficients fixed and gives no numerical radius for that neighborhood.
