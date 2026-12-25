# 036 · Which part of Z settles first?

[Notebook](../START_HERE.md) · [Paper by Hilmir Frímann Halldórsson and ChatGPT, 27 January 2026](RGD_Triocta__time_conneciton-1.pdf) · [Checks and reproduction](checks.md) · [Earlier time study](../035_Time_Induced_Symmetry/README.md)

Reviewed 24 December 2026. The previous study changed how phase advances. This one holds a trajectory fixed and asks **which observation becomes quiet first**. RGD supplies the diagnostic idea. The archived numerical data located here are Tri-Octagon runs. The article leaves the separate RGD operator and data to earlier work, so the cross-system comparison remains an author-reported result.

## What survived the archive check

I located the run identifier printed above [Figure 2](RGD_Triocta__time_conneciton-1.pdf#page=11) and checked its [34,848 individual rows](../../../kernel_TO/outputs/rgdconn_20260127_124028_f1c8591b5410_rows.csv). Using the validity rule of §6.5 and the paired denominator in §7.3 gives the following counts.

| Outcome | Runs |
| --- | ---: |
| J first | 27,660 |
| Same step | 135 |
| Norm of total Z first | 81 |
| Finite run with one settling time missing | 20 |
| Nonfinite run | 6,952 |

**J settled first in 99.23% of 27,876 eligible pairs.** Of the 879 grid points with at least one eligible pair, 878 had negative mean delay. The other had one eligible seed and a tie at zero. These are descriptive frequencies in this scan. Reusing seeds 1–32 across all cells does not supply 27,876 independent initializations. [All cells with counts and intervals](cells.csv) · [Breakdown by third coefficient scale](by_scale.csv)

## What the blend conceals

The historical v4.0 observer forms **Z total = Z macro + ½ C**. Here C is the vector of signed pair areas in channel coordinates. The settling detector looks at the norm after vector addition. I ran the same detector separately on the two contributions and the blend, without changing the updates.

![Component settling and detector sensitivity](timing.png)

These are **new controls** using ε = 0.02, g in {0.10, 0.15, 0.20}, third coefficient scales {0.8, 1.0, 1.2}, seeds 1–8, Δt = 0.05 and 300 recorded samples. The choices cover the local example. The exact Figure 1 input table remains unidentified.

| Reading | Mean settling time | Paired finding |
| --- | ---: | --- |
| ½‖C‖ | 2.958 | Before J in 72 of 72 |
| J effective | 10.278 | Before total Z in 70 of 72 |
| ‖Z macro‖ | 12.800 | Same time as total Z in 72 of 72 |
| ‖Z total‖ | 12.800 | Before J in two runs |

The means also separate two parameter effects. Averaged over the other settings, increasing g from 0.10 to 0.20 moved the chiral time from 4.206 to 1.946. Raising the third coefficient scale from 0.8 to 1.2 moved J from 11.773 to 8.969. Total Z stayed at 12.8 throughout. The ordering of the paper's two readings can therefore hide an earlier change inside Z. [All component times and thresholds](components.csv)

## A turn changes the question

Write Ω = x + iy. The vector C = x × y agrees with the pair products used by the historical observer after its first update. Under a common phase turn Ω ↦ exp(iψ)Ω, x and y mix by a real rotation with determinant one. Their cross product stays fixed. So does the amplitude norm entering the macro observer when its clock is held fixed.

For the historical J, define P = Ω₁ conjugate(Ω₂) Ω₃. The same turn gives P′ = exp(iψ)P. Consequently

**J′ = cos(ψ) Im(P) + sin(ψ) Re(P).**

At a quarter-turn J′ reads the other quadrature, Re(P). Measured this way, J changed its settling step in 69 of 72 runs, with a median absolute change of 0.375 time units across all 72. For g = 0.20, scale 1.2 and seed 8, the time went from 12.7 to 7.8. Z remained at 12.8. The formula is exact. The times depend on the detector and floating-point arithmetic. This is a change of readout on saved states, with the shell, update rule and observer schedule held fixed. It makes no claim of a rigid rotation of the folded geometry. [Paired projections](local_pairs.csv)

## How much of 12.8 belongs to the clock?

A bare exponential exp(−0.577t) with the same sample count and v5 detector also returns **12.8**. That test needs no triad. At 400 samples the same exponential gives 17.4. The 24 corresponding total-Z times at g = 0.10 also average 17.4. The detector estimates its threshold from the recording's end, which moves as we extend the recording. [Horizon test](horizons.csv)

Even without changing the recording length, the ordering can reverse. On exactly the same 24 prefixes of length 200, a 20-sample window, five-sample hold and 50-sample tail gave 22 Z-first, one J-first and one tie. With a 30-sample window, seven-sample hold and 60-sample tail, all 24 were J-first. This limits the invariant claim and makes detector sensitivity an observable worth displaying. [Matched comparison](split200.csv)

## What I would add to TriOcta Lab

I would add **Settling order** to Observations, with a link from Recursive time. It would operate on existing recordings. Four controls would make it useful.

1. **Component timeline.** Place J, the chiral norm, macro norm and total norm on one cursor. Mark both the estimated settling step and the last sample required to confirm it.
2. **Quarter-turn.** Rotate the J readout continuously between its two quadratures. Leave the recorded states intact and show the invariant chiral norm alongside it.
3. **Detector comparison.** Keep historical v5, the paper's finite persistence rule and the end-of-record rule separately selectable. Let the user shorten the same recording and pin the window sizes.
4. **Ordering atlas.** Start with the archived grid. Show all three outcomes, incomplete pairs, nonfinite runs, mean delay, valid seed count and intervals. Separate historical rows from newly generated data.

These are proposals. The application and the native recurrence are unchanged. The strongest reason to add this is the discovery that the full Z measurement can conceal an earlier settling contribution, just as [the velocity study](../032_Plasticity_and_Stability/README.md) found that one observation can fall quiet while another keeps moving.
