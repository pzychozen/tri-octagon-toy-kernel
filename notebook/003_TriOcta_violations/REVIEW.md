# 003 · The 9-Form / 12-Phase Structure of Collapse Dynamics

Hilmir F. Halldórsson and GPT-5 · 5 November 2025 · 18 pages · Read 24 December 2026

[Paper 003](TriOcta_violations.pdf) · [Paper 002](../002_D24/TriOctagon_D24-CP-Octant-Ridge.pdf) · [Paper 001](../001_TriOctagon/TriOctagon.pdf) · [Illustrated notes](output/pdf/003_Collapse_construction.pdf) · [Checks](verify.py) · [Results](results.json) · [Notebook](../START_HERE.md)

## 1 | What returns after collapse?

**The authors’ question.** How can a system go through a change of curvature, emerge at another scale and still belong to the same geometric class? Pages 2-8 distinguish three pieces of information to describe that passage.

| Symbol | Meaning in this paper | Source |
| --- | --- | --- |
| s | Geometric stability class | §§1-2 |
| ϕ | Direction of curvature flow along a boundary | §3 |
| κ | Curvature scale or amplitude | §4 |

### The nine forms and the twelve phases

Figure 1 names nine forms. The paper identifies each by how its boundary holds curvature. It lists the void, circle and line alongside six polygons. The twelve petals of figure 2 describe orientations of flow. They do not add twelve more forms. Page 5 explicitly distinguishes that flow from physical rotation of an object.

[Figure 1. The nine named forms and the two sets of angular markers from page 5.](output/pdf/003_Collapse_construction.pdf#page=1)

**The path described on pages 5-7.** Curvature concentrates along a petal. At a critical scale the path crosses the central cusp, then emerges along the opposing petal. Figure 3 places this passage on a loop with a twist. The authors call it the Möbius transition. What recurs in the description is the form class. The curvature scale can differ.

**What nine counts here.** Paper 001, §6, uses nine to express completion and discusses eight directions plus a radius. Paper 003 explicitly lists s₀ through s₈. I keep those meanings separate. The list is given as a premise here. Section 2 gives no energy functional or stability calculation establishing that only these nine forms are possible.

## 2 | Following the printed steps

**Page 8, discrete map.** Each step applies a successor S to the identity label, advances the angle by π/12 and multiplies the old scale by a factor evaluated at the old phase. For readability, primes mark the next step.

> s′ = S(s)             ϕ′ = ϕ + π/12
> κ′ = κ exp[λ₀ + λ₁ cos(12ϕ)]

### One step reverses the modulation

Adding 15° to ϕ adds 180° to the cosine argument. Write c = cos(12ϕ). The first scale multiplier is exp(λ₀ + λ₁c) and the second is exp(λ₀ − λ₁c). Their product is exp(2λ₀). Thus λ₁ can change the intermediate scale even when its effect cancels across a pair of uninterrupted steps.

| Steps | Phase advance and cosine | Scale factor |
| --- | --- | --- |
| 0 | 0°     ·     c | 1 |
| 1 | 15°     ·     −c | exp(λ₀ + λ₁c) |
| 2 | 30°     ·     c | exp(2λ₀) |
| 12 | 180°     ·     c | exp(12λ₀) |
| 24 | 360°     ·     c | exp(24λ₀) |

**The opposite side matters.** After twelve updates the angle points opposite its start. The cosine already has its initial value, and the scale differs if λ₀ is nonzero. After twenty-four updates the angle itself returns modulo 2π. These statements follow for every starting phase, with constant parameters and no intervening reset.

### What the equations leave open

The identity after twelve steps is S applied twelve times to s. The paper names S without giving its values. Figure 1 mentions an octagon-to-circle return at the next scale. Page 7 describes a return to the same class. The relation between these two descriptions is left open.

The phase and scale updates contain no s. Starting with different form labels but equal phase, scale and parameters gives identical phase and scale histories under this map. The formula has no test for κ reaching the critical scale and no rule for redistribution there.

The half-turn therefore cannot determine when the cusp is crossed or which identity emerges. No successor, reset or identification of opposite directions was added to the checks.

## 3 | Counting the phases

**One name, two conventions.** Paper 002, pages 3-4, draws 24 directions at 15° intervals. Paper 003, page 5, uses D₂₄ for the 24 symmetries of a dodecagon, including its 12 rotations and 12 reflections. It retains 15° as a half-step. The numerical increment is shared. Its role has changed.

[Figure 2. One turn of the printed modulation. A 15° step reverses its sign and a 30° step restores it.](output/pdf/003_Collapse_construction.pdf#page=3)

The twelve positions kπ/6 are 30° apart. For cos(12ϕ) they are maxima. The twelve intervening positions are minima. Walking in 15° increments from zero visits both sets. This accounts for the two spacings in §3 while keeping the page 5 angle modulo 2π.

### Checking the CP phase on page 9

The paper uses δ = 2ϕ − π/2 for the observable CP phase. Its two proposed values, −105° and −75°, correspond near zero to ϕ = −7.5° and +7.5°. Substitution gives the following check, with derivatives taken in radians.

| ϕ | cos(12ϕ) | Derivative |
| --- | --- | --- |
| −7.5° | 0 | +12 |
| 0° | +1 | 0 |
| +7.5° | 0 | −12 |
| 15° | −1 | 0 |

The derivative is −12 sin(12ϕ). It vanishes for ϕ = mπ/12 with integer m. The proposed pair lies at zero crossings of the modulation. The separate family printed on page 9, −π/24 ± kπ/6, maps to −105° plus multiples of 60°. It includes −105° but misses −75°. The paper’s stationarity calculation therefore leaves the selection of the pair unresolved.

## 4 | What the continuous law supplies

**Pages 8 and 15.** The continuous equations connect phase speed to scale and scale growth to phase. In the synthetic examples the authors take Ω(κ) = γκ. The exponent p = 12/π is assigned from the count of phases and the circle. The paper gives no time-step scaling that derives these equations from the discrete map.

> dϕ/dt = Ω(κ)          dκ/dt = A κᵖ [1 + η cos(12ϕ)]          p = 12/π

### Growth rate and phase speed

For η = 0 the bracket is one. At η = 0.95 it runs from 0.05 to 1.95. For A and κ positive, the scale grows throughout this range. Its growth rate can rise and fall. A decline in κ or a restart after collapse would require a further part of the description. Likewise, when γκ is positive the phase keeps advancing even at minimum growth. A slow change of scale alone does not establish phase locking.

### What the physical readings rely on

**Chirps, pages 11-12 and 15-17.** Holding scale fixed while averaging over one 30° period gives a mean bracket of one. The exponent remains 12/π, about 3.81972. This agrees with the unmodulated case in §8. It does not give the 11/3 value claimed in §6. The log slope on page 16 can be checked directly wherever the logarithms and derivative exist. With q = dϕ/d log κ, it is

> d log(dκ/dt) / d log κ = p − 12η sin(12ϕ) q / [1 + η cos(12ϕ)]

**Vorticity, pages 13-14.** The authors associate the CLM equation with direct amplification and the added transport term in the second equation with movement of the concentration. No reduction from those spatial fields to the scalar κ, ϕ equations is supplied. The proposed connection remains open.

**Evidence.** Section 8 identifies the examples as synthetic. Figure 7 overlays the two traces. Figure 8 shows a return map although its caption describes a slope plot. The constants, initial data and numerical procedure needed to reproduce those trajectories are incomplete. These notes check the printed formulas only. Section 9 lists proposed measurements.

### Replay

From 003_TriOcta_violations in Command Prompt, run conda activate torment and then python -B verify.py. Python 3.11.15 and SymPy 1.14.0 check the source hashes, all 24 half-steps and the symbolic identities. No random inputs or numerical tolerances are needed. Results are saved in results.json.
