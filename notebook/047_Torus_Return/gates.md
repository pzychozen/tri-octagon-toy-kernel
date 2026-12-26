# Six openings on each end

**A relative 30° offset creates twelve distinct angular windows at scale 0.84 if the two ends can fit independently.** Each end here evaluates the complete [043 inner arc test](../043_Monster_Cube/inner_gate/README.md) in its own frame. This is a proposed pair of observers. The older NGI channel test uses fixed vertex pairs with no blocking vertex inside their diameter ball. The two tests answer different questions. Twelve arc windows by themselves imply no decoding accuracy.

## Which angle changes?

Hold the panels fixed and let the contact angle at the lower end be θ. The upper observer uses δ − θ for a turned mount, or δ + θ for a co-rotating mount. δ is an offset of the **relative** angle. A common rigid rotation of a whole contact assembly leaves the dot products within that assembly unchanged. A top-to-bottom reflection through the waist also preserves an unshifted opening calendar. For this binary arc test, changing the sign of θ alone has the same effect as leaving it unchanged. Individual flags can still differ. The NGI fixed-vertex masks can distinguish the two directions.

All three octagons have equal binary eligibility at a given end. The gate supplies no choice of route among the three. A separate routing rule is required. The two complete observers differ from slicing one already assembled cube by height. At 28.5° both cuts of panel 0 are above the center. At 31.5° both are below it, and at 30° a pair occurs on each side. See the actual cut heights in [gates.json](gates.json).

## How much listening time?

The 043 supports give one strict angular window around 30° in each 60° sector at the default scale. Its width W is about 3.439906°. At δ = 30° the upper windows center at multiples of 60° and the lower ones halfway between. Each retains its original duration in a uniform turn.

For offset distance d folded to [0°,30°], the overlapping angle per 60° sector is

    B = max(0, W − d) + max(0, W − (60° − d)).

The union has angle 2W − B. This counts overlapping time once. For equal, uniform rotation the coverage fractions are as follows.

| Scale | Offset | Each end | Either end | Both ends |
|---|---:|---:|---:|---:|
| 0.78 | 30° | 0% | 0% | 0% |
| 0.84 | 0° | 5.733% | 5.733% | 5.733% |
| 0.84 | 30° | 5.733% | 11.466% | 0% |
| 0.90 | 30° | 41.962% | 83.924% | 0% |
| (1 + √3)/3 | 30° | 50% | 100% by duration | 0% |
| 0.92 | 30° | 57.565% | 100% | 15.130% |
| 0.99 | 30° | 100% | 100% | 100% |

At the exact transition there are twelve isolated double tangencies. Neither side is open at those instants. The window count in [return-gates.js](../TriOcta_Lab/web/return-gates.js) counts connected open components on the circle, including one for a continuously open turn. Boundary instants use the instantaneous mask. Segment lengths omit endpoints. Real elapsed time under nonuniform motion must be measured from that motion.

A 12-tick counter sampling every 30° at the default scale can report 12 hits or zero just by adding 15° to its starting bearing. Even 360 ticks can report 36 or 48 hits. The correct uniform fraction comes from angular widths. Counting a detected opening at every tick of a particular counter can be misleading.

## Why a common radius changes the answer

Each independent contact radius is s (√6/8) sec α for fold angle α between 0° and 30°, with s the scale of the inner copy. At a 30° offset, the other end uses 30° − α. A single common radius that respects both wire bounds can be at most s (√6/8) sec 15°. The panel planes are at distance √3/6. Every point of a directed arc lies on its enclosing sphere, so a strict crossing is impossible when

    s ≤ (√3/6) / ((√6/8) sec 15°) = (1 + √3)/3 ≈ 0.910683603.

This rules out twelve strict openings for the shared-radius version at 0.84. The bound is attained as a tangency at α = 15°. For the independent version the very same threshold marks both the onset of simultaneous contact and the end of all blind angles. With t = (1 − √3 tan α)/2, the complementary sector parameter u obeys (2 − t)u = 1 − 2t. They straddle 2 − √3. At this midpoint the largest reduced support is 3(√3 − 1). Strict crossing requires s times the support to exceed 2.

The Lean module TriOctagon.ReturnGates proves the threshold and midpoint comparisons under this reduced chart, the shared squared-radius cap and the alternating hits versus missed grid. It assumes this angular parametrization. The packet task, the unfolding of timing and any feedback are separate tests.

## Check the data

Run `node tests/return-gates.mjs` from TriOcta_Lab using Node 24. Add `--write` to regenerate the numerical record. The check compares the support formulas with 4,976,640 directed arc evaluations, including 288,576 finite cuts, over eight scales, three offsets, two radius rules and 720 angles. A separate 36,000-midpoint sweep per row records common-radius availability. Tangencies use the historical tolerance of 10⁻¹² in outer panel width units.
