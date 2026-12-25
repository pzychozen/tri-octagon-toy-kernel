# 004 · Twelve-Phase Symmetry from the Interaction of √3 and φ

A Scale-Invariant Reciprocal-Asymmetry Ladder of {√3, φ, π, e}

Hilmir F. Halldórsson and ChatGPT 5 · 5 November 2025 · 9 pages · Read 24 December 2026

[Paper 004](Scale_Invariant_Reciprocal_Asymmetry.pdf) · [Paper 003](../003_TriOcta_violations/TriOcta_violations.pdf) · [Illustrated notes](output/pdf/004_Asymmetry_construction.pdf) · [Checks](verify.py) · [Results](results.json) · [Notebook](../START_HERE.md)

## 1 | Why does twelve come up here?

**The question on pages 4 and 7-9.** Can a comparison between triangular geometry and recursive self-similarity give a number close to one twelfth before any phases are drawn? The authors represent the two ideas by √3 and the golden ratio φ = (1 + √5)/2.

### Comparing the two directions

For positive a and b, the paper compares a/b with the ratio obtained by reversing the order. The absolute difference Δ measures how far the two ratios are apart. Equation (1) then divides that difference by the geometric mean. Equal inputs give zero. Exchanging the inputs leaves both quantities unchanged.

> Δ(a, b) = |a/b − b/a|                 θ(a, b) = Δ(a, b) / √(ab)

For a = √3 and b = φ, the ratios differ by 0.1362939104. The geometric mean is 1.6740720047. Dividing gives the smallest θ among the six distinct pairs on page 4.

[Figure 1. The computed value and one twelfth on an enlarged number line.](output/pdf/004_Asymmetry_construction.pdf#page=1)

**What the authors mean by the offset.** Pages 8-9 explicitly keep a gap between the result and 1/12. They describe twelve as an emergent scale. The gap survives exact evaluation. Relative to one twelfth, 2.3% is a rounded description. The precise gap slightly exceeds 2.3% if “within” in §8 is read as a strict upper bound.

**Where this fits.** Paper 003, pages 5 and 8, already describes twelve orientations and puts 12 into the cosine of the phase. Here φ denotes the golden ratio. The earlier phase ϕ varies along a trajectory. Paper 004 asks a separate arithmetic question about twelve and leaves the mapping to a phase trajectory open.

## 2 | Checking the distance from 1/12

**Pages 8-9, Theorem 1.** The shortest verification uses the exact identity φ² = φ + 1. Since 3 exceeds φ², the absolute value in the numerator has a definite sign.

> θ(a, b) = |a² − b²| / (ab)^(3/2)
> 3 − φ² = 2 − φ = φ⁻²
> θ(√3, φ) = φ⁻² / (√3 φ)^(3/2) = 1 / [3^(3/4) φ^(7/2)]

### The closed form and the decimals

| Quantity | Pages 8-9 | Direct evaluation |
| --- | --- | --- |
| θ(√3, φ) | 0.081412… | 0.081414604614 |
| 1/12 − θ | 0.001921… | 0.001918728720 |
| Gap as share of 1/12 | About 2.3% | 2.30247446% |

Both printed bounds hold. The value lies strictly between 0.08141 and 0.08142. The gap is below 0.00193, which also verifies the weaker bound of 0.002 on page 7. The final digits printed on page 8 differ from the value of its own exact expression.

**Exact check of non-equality.** The paper cites the irrationality of φ. To check this particular expression, raise its reciprocal to the fourth power and reduce powers using φ² = φ + 1.

> 1 / θ⁴ = 27 φ¹⁴ = 27(377φ + 233)

This is irrational, so θ must be irrational too. The check in verify.py compares the same expression with rational endpoints by squaring positive quantities. It places θ strictly between 0.081414604613592925 and 0.081414604613592926.

### What happens in the page 7 proof

The ratios of consecutive Fibonacci numbers approach φ in the limit. At n = 5 the ratio is 8/5. Substituting these integers in the identity used in Lemma 3 gives two different answers.

> 8² − 3 × 5² = −11                       (−1)⁵ = −1

The denominator √(√3 φ) is fixed at about 1.67407. It cannot approach 1/12 as n grows. The bound follows independently from the later closed form.

## 3 | Which pairs make up the ladder?

**Pages 4-6, §§6-11.** The paper associates (√3, φ) with symmetry, (π, e) with modulation and (φ, e) with a transition between recursive and exponential growth. There are two claims to check. Do the three named pairs increase in that order? Are they the lowest three among all pairs?

### All six pairs from {√3, φ, π, e}

The table uses equation (1) on distinct unordered pairs. Reversing a pair repeats its result. Including identical inputs would add zeros.

| Pair in rank order | θ by equation (1) | Value in §7 |
| --- | --- | --- |
| 1     √3, φ | 0.0814146046 | 0.08141 |
| 2     π, e | 0.0993988034 | 0.09940 |
| 3     √3, e | 0.4296239344 | Unlisted |
| 4     φ, e | 0.5172354063 | 0.24473 |
| 5     √3, π | 0.5412102063 | Unlisted |
| 6     φ, π | 0.6327407412 | Unlisted |

**The distinction on page 6.** Corollary 1 holds. The three named values increase in their stated order. Proposition 1 also claims the three lowest ranks. The pair (√3, e) takes third place, so the named pairs rank first, second and fourth.

**The second comparison in §8.** The value at (π, e) lies about 0.00060120 below 1/10. The paper does not specify the other normalization schemes invoked there.

**The value called θ_lock on page 3.** Substituting φ and e directly gives the following calculation. The source of 0.244729 remains open under the printed definition.

> |φ/e − e/φ| / √(φe) ≈ 1.0847491214 / √(φe) ≈ 0.5172354063

### Page 3 uses a different set

Section 1 lists {π, √2, φ, e}. Section 3 describes minimizing the unnormalized Δ and then displays a normalized value. I checked both readings. The smallest nonzero Δ is 0.2700907567 at (√2, φ). The smallest nonzero θ is 0.0993988034 at (π, e). Neither calculation selects (φ, e) as the minimum. The two sets are preserved separately in results.json.

## 4 | What survives a change of scale?

**Page 6, Lemmas 1 and 2.** Swapping a and b reverses the sign inside the absolute value and leaves the product ab unchanged. Exchange symmetry follows. Multiplying both inputs by a positive λ has a different effect.

> Δ(λa, λb) = Δ(a, b)               √[(λa)(λb)] = λ √(ab)
> θ(λa, λb) = θ(a, b) / λ

**Where the proof changes.** Page 6 correctly cancels λ in both ratios. The last line multiplies the resulting fraction by an extra λ. Equation (1) supplies no such factor. Doubling the inputs halves the result.

[Figure 2. The same input pair before and after multiplying both entries by two.](output/pdf/004_Asymmetry_construction.pdf#page=4)

**What stays fixed.** A common positive multiplier preserves the ranking because every θ is divided by the same number. The distance to the fixed reference 1/12 depends on the actual input values. The constants in the paper are dimensionless. Changing an external drawing while keeping those constants fixed leaves the calculation untouched.

### What carries forward

For the four constants on page 4, the pair the authors associate with triangular geometry and recursion comes first. Its exact offset from 1/12 is established. Page 2 leaves physical and energetic interpretations open. This paper gives no rule that converts θ to a phase increment, enforces a twelve-step return or sets an NGI parameter. I carry forward the comparison and the authors’ interpretation separately.

### Replay

In Command Prompt, from 004_Reciprocal_Asymmetry, run conda activate torment and then python -B verify.py. Python 3.11.15, SymPy 1.14.0 and mpmath 1.3.0 check the source hash, algebra and both sets of pairs. The script uses 80 decimal digits, a 10⁻⁷⁵ absolute tolerance for equivalent formulas and disjoint 60-digit intervals for rankings. No random inputs are used. The results are in results.json.
