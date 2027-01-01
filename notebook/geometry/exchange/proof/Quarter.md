# Opposite-ray crossings between readings

[The Arb check](../source/cross/quarter.py) finds **seven simple crossings on the five exchanging paths**. The sixth path, the straight host-frame chords of 3B, has none. Across all 13 committed samples (including returns) and 10 prestages, the real part of the normalized shape ratio is greater than $3837/10000$. Every crossing is strictly between these samples.

Let $a,b$ be the two Fourier coefficients in [the return verifier](../source/cross/verify_cross.py), $g$ the centroid, $p$ a maximizing origin and $S=(a/b)/(a_0/b_0)$. Then $((p-g)/b)^2=-2a/b$. Thus $S<0$ on the real axis precisely when the complex vector $(p-g)/b$ is perpendicular to its initial direction. This test is independent of common rotation and of the sign chosen for either root. It does not assert a quarter turn in fixed laboratory coordinates.

Each exact bracket below is $[m,m+1]/2^{26}$. Ticks start at zero. Local time goes from 0 to 1 along the **specified piece**. The kick has its own time coordinate beginning at the prestage. The displayed decimals are rounded bracket midpoints.

| Case | Tick | Piece | $m$ | Local time |
|---|---:|---|---:|---:|
| 3A | 2 | Chord | 42613799 | 0.63499510 |
| 3A | 2 | Kick | 45932723 | 0.68445092 |
| 3B | 0 | Amplitude | 32476698 | 0.48394052 |
| 3B | 1 | Amplitude | 32174149 | 0.47943219 |
| 3B | 2 | Amplitude | 32338603 | 0.48188274 |
| 4 | 1 | Chord | 46769852 | 0.69692511 |
| 4 | 1 | Kick | 50785008 | 0.75675560 |

The script re-isolates all three roots. It evaluates
$Y=a\bar b\,\bar a_0b_0=|b a_0|^2 S$
and its derivative by interval arithmetic over each whole piece. A positive real part or an imaginary part separated from zero excludes the opposite ray. On the remaining cells it requires strictly negative real part and strictly signed imaginary derivative, then uses endpoint signs. Ambiguous cells are bisected. All seven brackets have negative-to-positive imaginary transitions on the negative real ray, contributing clockwise winding $-1$ each. The same tests exclude zeros of $Y$ throughout. These results apply to the two specified reconstructions between updates.

Run `conda activate torment` and `python -B source/cross/quarter.py` from the exchange directory in Command Prompt. The [recorded log](../arb/quarter.log) includes the real enclosures over each bracket, imaginary endpoint bounds and derivative bounds.
