# How a third point changes which pairs can meet

[Calculation](ball.mjs) · [Counts](table.csv) · [All pair windows](pairs.csv) · [Sampling test](grid.csv) · [Geometry checks](audit.json)

**On this rule, the useful predictors are which half of the shell each point occupies and which shell holds the seam endpoint.** Different seam groups and matching groups have identical full-turn coverage per candidate. Their openings occur at different angles.

## A separate geometric test

Use the [043 mesh](../../../notebook/043_Monster_Cube/geometry.json), [its two sets of vertex labels](../../NGI_11_20261226/counts/README.md), and the center. For every pair p,q, imagine a ball with the segment pq as diameter. A third site k blocks the pair if

    (p−k) · (q−k) ≤ 0.

This is the closed-ball Gabriel graph. A point exactly on the sphere counts as a blocker. There is no adjustable sensing distance. The third sites are the other 35 marked points. The faces themselves do not obstruct these mathematical comparisons. This new observation neither carries a signal nor removes any of the 42 material edges.

A common rotation and positive rescaling preserve every sign. At aligned ratio 0.84, 69 of 666 are eligible and 597 blocked throughout. The relative-turn experiment keeps the outer shell at width one. The inner shell turns by θ and scales by s = b/(cos τ + √3 sin τ), where τ is the distance to the nearest multiple of 120° and b is the starting ratio. This keeps its maximum projection on any outer panel normal at b√3/6.

## One full turn at b = 0.84

| Class | Candidates | Open at 0° | Ever open | Always open | Switches | Mean time open per pair at uniform speed |
|---|---:|---:|---:|---:|---:|---:|
| Different seam groups | 216 | 0 | 84 | 0 | 168 | 8.692% |
| Same seam group | 108 | 18 | 42 | 0 | 84 | 8.692% |
| Same shell | 306 | 33 | 54 | 33 | 126 | 17.017% |
| To center | 36 | 18 | 18 | 18 | 0 | 50% |
| **All** | **666** | **69** | **198** | **51** | **378** | **14.750%** |
| Panel edges, already included above | 42 | 21 | 42 | 21 | 126 | 95.409% |

The 198 consist of 51 always open and 147 that switch. The other 468 remain blocked. The aligned pose admits all 21 inner material edges and blocks all 21 outer ones under this test. Both shells retain their actual edges.

For example, outer 0 and inner 0 are eligible within 51.754° of zero. Outer 0 and inner 10 have the same width around 120°, and outer 0 and inner 3 around 240°. More generally, a 120° advance permutes the inner sites and cycles their three group labels. Each cross-shell pair has two shifted copies, one same-group and two different-group cases across the triple. Each has identical angular availability up to translation. Thus the two groups have equal mean duty at uniform speed, and also for any clock whose dwell density repeats every 120°. A controller could break this equality by favoring a particular labeled sector.

The cross-shell pairs that open over a full turn are exactly **126 out of 324**. For opposite signs of z all 162 remain blocked. For equal signs, use E for one of the six shared-edge endpoints and R for one of the twelve other rim vertices.

| Outer → inner roles | Candidates | Ever open | Angular width at b = 0.84 |
|---|---:|---:|---:|
| E → E | 18 | 18 | 103.508° |
| E → R | 36 | 36 | 48.139° |
| R → E | 36 | 0 | 0° |
| R → R | 72 | 72 | 85.376° or 96.355° |

The arrows specify placement. Each edge is undirected. At b = 0.78, 0.84 and 0.99 respectively, each of those 126 pairs opens once, and mean duty over all 324 pairs increases from 8.411% to 8.692% to 9.634%. The E → R width grows from 45.562° to 48.139° to 56.559°. In contrast, the mean count across all 666 falls from 98.954 to 98.234 to 96.886. Enlarging the inner shell can block outer-to-outer comparisons at the same time it helps inter-shell ones.

## Why the classification holds

Here is an argument for which cross-shell pairs ever open at any fixed 0 < b < 1, independently of sampled angles. The numerical widths above are specific to the three tested scales.

* **Opposite halves.** Reflect the endpoint with smaller absolute height across z = 0. Its reflection is a distinct site. Its displacement from that endpoint is vertical, and the other endpoint lies at least as far along that direction. Hence the test dot product is nonpositive.
* **Matching roles on one half.** All vertices of a single shell lie on the same sphere. Turn the inner vertex until its radial direction coincides with the outer one. The diameter ball lies in the radial interval between their two spheres and touches either sphere only at the corresponding endpoint. Every other site is outside.
* **E outside, R inside.** By symmetry take p at the upper seam and rotate the inner panel containing the selected R until the panel faces p horizontally. Write L for the unscaled rotated R. Then s = b/2, and p·L is maximal among the rotated inner vertices, since the panel supports the shell and L has maximum height. For each other rotated vertex k, the blocker expression at sk equals s p·(L−k) + s² k·(k−L) > 0 by equal radii. For an outer witness k at distance d from p the expression is at least d[(1+s)d/2 − s|L−p|]. Here d ≥ √2−1 and |L−p| < 1.5(√2−1), so this is positive. The center also clears because p·L > 0.
* **R outside, E inside.** A direct neighboring witness always blocks this assignment. The bound is given below.
* **Center.** Every inner vertex is eligible by radial order. For an outer vertex, take its corresponding inner vertex after the nearest 120° relabeling. Their directional cosine is at least cos τ, and cos τ(cos τ + √3 sin τ) ≥ 1 for 0 ≤ τ ≤ 60°. This places the inner site strictly inside the center-to-outer diameter ball.

### The neighboring witness

Reflect to positive z. Set A = (√2−1)/2, R₀ = 1/√3, B = 1/2−A, H = B/2, J = √3 H, D = R₀−J, r = √(D²+H²), β = atan(H/D) ≈ 24.343°, W = 2A². In coordinates pointing outward along the inner seam's horizontal radius the inner E is s(R₀,0,A). Its two inner R neighbors are s(D,±H,1/2). Pick the sign matching the outer R's tangential component. If its azimuth relative to this seam is ψ, the blocker expression divided by s becomes

    r(J cos ψ − H |sin ψ|) − B/2 + s W.

When τ ≥ β this is bounded above by Jr − B/2 + W/(cos β + √3 sin β) < −0.0035. For τ ≤ β, the outer rim azimuth has distance at least β−τ from the rotated seam direction. The largest value of J cos ψ − H |sin ψ| over that range occurs at the closest allowed angle. With L(t) = 1/(cos t + √3 sin t) the upper bound is

    f(t) = (JD−H²) cos t + HR₀ sin t − B/2 + W L(t),   t = τ.

It has f(0) = 0 and f(β) < −0.0035. In radians f″ ≥ −Jr + W L(β)(8L(β)²−1) > 0.017. Thus f is convex and never positive between the endpoints. Since b < 1 the actual expression is strictly smaller. The adjacent inner site blocks the pair.

## Numerics and replay

On each 60° sector, set t = tan(local angle/2). All coordinates have the same positive denominator, either 1−t²+2√3 t or 2(1−t²), with quadratic numerators. Each third-site test reduces to a polynomial of degree at most four. The script partitions at derivative roots, bisects sign changes and checks the cuts and intermediate intervals. This is a floating-point root search, with 10⁻¹¹ tolerance on the squared-length test. Each of 1,170 switch events was checked independently using the maximum over the 54 vertex-panel projections, both at the root and 0.00001° on each side. No persistent ties or isolated touches were found. Counting boundary ties as eligible would affect instants only.

The 378 switches at 0.84 occur at 66 distinct angles. Sampling every 30° from 15° observes just 252 switches, despite recovering every ever-open pair. Both tested 0.1° offsets found the full count for all three ratios. In [the pair table](pairs.csv) IDs 0–17 are outer, 18–35 are inner and 36 is the center. The initial column is +1 for eligible, −1 for blocked. Switch signs specify what happens immediately after each listed angle.

From a Conda-enabled Command Prompt in this directory, run

~~~cmd
conda activate torment
node ball.mjs
~~~

The default checks the saved files. Adding `--write` regenerates these four local data files. No native kernel, clock, or learning code is invoked.
