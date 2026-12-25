# What the signed readings retain

These statements use exact arithmetic. The recurrence in [Native.lean](TriOctagon/Native.lean) supplies the three-site state for the intensity budget. The scalar map is an independent Science Atlas observer.

## Signed areas and intensity

[Readouts.lean](TriOctagon/Readouts.lean) uses the namespace `TriOctagon.Readouts`. Its channels A, B, C are 0, 1, 2. The frame fixes the signs of both components of W. Here I denotes total intensity, C the signed area triple and B the bilinear square ∑zᵢ² without conjugation.

| Theorems | Checked statement |
| --- | --- |
| `area_conj_mul`, `area_real_mix`, `area_scale` | A channel pair measures Im(conj(u)v). Real mixing multiplies the result by the determinant. Common complex multiplication scales it by the squared modulus. |
| `common_phase`, `mirror_signed`, `mirror_squared` | A common unit factor preserves W, Γ and I. Complex conjugation reverses W and Γ while preserving their squares, I and the squared modulus of B. |
| `reconstruct`, `same_readouts_iff`, `hidden_mirror` | W together with Γ determines C. A Fourier triple and its conjugate have W = 0 and opposite nonzero Γ. This reconstructs C only. |
| `gram`, `gram_bilinear`, `axial_accounting`, `intensity_split` | I² = 8‖W‖²/3 + 4Γ²/3 + ‖B‖², including the origin. Only `shares_sum` assumes I > 0. |
| `axial_bound`, `axial_equality`, `sharp_example` | ‖W‖² ≤ 3I²/8 with equality exactly at B = Γ = 0. The triple (1,1,i√2) has I = 4 and ‖W‖² = 6. |
| `step_intensity`, `intensity_budget` | For the deterministic native step, ΔI = 2ε∑ᵢ(kᵢ−sᵢ)sᵢ − 2g∑ᵢ<ⱼ‖zᵢ−zⱼ‖² + ∑ᵢ‖preᵢ−zᵢ‖² where sᵢ = ‖zᵢ‖². Synchronization leaves the prestage intensity intact. |
| `intensity_drift` | From (1,1,1), ε = 1/10, g = 1/60 and wells (999/1000,1,1001/1000), ΔI = 1/50,000,000 for every synchronization strength. This includes the paper's 1/300 and rules out general intensity conservation. |
| `signed_return` | Assuming Z(t+T) = −Z(t), Z returns at 2T and Z²/2 at T. Nonzero Z distinguishes the two parities. Existence and least periods of a continuum orbit remain separate questions. |

See [the paper review](../notebook/045_Science_Atlas/PAPERS.md), [the kernel review](../notebook/045_Science_Atlas/SRG_KERNEL.md), [Paper G](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex), and [GM01, D3–D5](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM01/GRAVITY_AND_MAGNETISM.md#L101). The identities alone supply no physical units, forces or field equations.

## Clock and Z lens

For arbitrary inputs in the closed interval [−1,1], `ema_interval` proves the same interval is invariant. With constant input b, `ema_decay` gives mₙ − b = 0.99ⁿ(m₀ − b). The specialization `memory_eq_ema` connects this calculation to the cubic input below.

[Lens.lean](TriOctagon/Lens.lean) uses `TriOctagon.Lens` and the same signed areas. It follows [Paper E §§3–4, 19](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_E/v0.1.1/PAPER_E_Z_MANIFOLD_v0.1.1.md), [the scalar variants](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/z_manifold.py) and [the Gram diagnostic](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics/z_diagnostics.py#L166).

* With amplitude a fixed, `harmonic_shift`, `first_four`, `two_ticks` and `four_ticks` give the repeating twelve-sector sequence a(c,s,−c,−s), with c = cos(3ℓ) and s = sin(3ℓ). For a ≠ 0, `exact_hit` proves that some integer tick has magnitude |a| exactly when the lock ℓ is a multiple of π/6. `macro_cone` gives the squared horizontal radius z² at any height. These are angular statements with a supplied clock.
* The real and imaginary channel columns have squared lengths X,Y and dot product H. Combining `Readouts.gram` with `chiral_slack` gives (I/2)² − ‖C‖² = ((X−Y)/2)² + H². `chiral_equality` characterizes equality by equal column lengths and orthogonality.
* The staged K scalar multiplies the harmonic by exp(−γt). The committed H scalar adds the current average m. `staged_flip` and `committed_flip_iff` show that only zero offset preserves sign reversal under θ ↦ θ + π/3 at frozen inputs.
* H advances the average once using J = Im(z₀ conj(z₁) z₂) on the newly committed state. The innovation is j = J/(1+|J|). `memory_sum` expands m′ = 0.99m + 0.01j for every finite history. `memory_bound` proves |m| < 1 after a positive number of updates from |m₀| ≤ 1. Input index 0 is the first new state. The historical constructor's stored zero row is outside this readout.
* `mirror_response` shows exactly what the two versions can distinguish. A triad and its conjugate at the same clock and initial average give identical K readings. After one update their H difference is j/50. For (i,i,i) versus (−i,−i,−i), `imaginary_witness` gives 1/100. This sign information comes from the added cubic average. It establishes no native memory or spatial attachment to scaffold openings.

## Reciprocal shells

[Reciprocal.lean](TriOctagon/Reciprocal.lean) uses `TriOctagon.Readouts.Reciprocal`. The [desktop review](../notebook/045_Science_Atlas/DESKTOP.md) and [Reciprocal shells observer](../notebook/TriOcta_Lab/web/atlas-desktop.js) specify the plus convention on the positive diagonal. Its λ is independent of the synchronization coefficient.

```text
f(x) = (λx⁴ + λx² + 1)/(x⁴ + λx² + λ),   x > 0,   λ > 0.
s = x + 1/x.
```

The hinge x = 1 is always fixed. For x ≠ 1, `fold_gt`, `fixed_iff` and `swap_iff` reduce the problem to s > 2, with s² + (1−λ)s − 1 = 0 for a fixed point or λs = 1 for a reciprocal exchange. `larger_spec` constructs the larger representative. `fixed_exists` and `swap_exists` give the sharp thresholds.

| Parameter | Other positive returns within two steps |
| --- | --- |
| 0 < λ < 1/2 | One pair interchanged by f. At λ = 2/5, `swap_witness` checks 2 ↔ 1/2 in the original fraction. |
| 1/2 ≤ λ ≤ 5/2 | None, including both endpoints. |
| λ > 5/2 | One reciprocal pair, each point fixed. |

The last column uses two additional algebraic checks. `period_two_iff` proves any distinct positive two-cycle must be reciprocal by factoring the difference and product of its two image equations. `same_shell` proves uniqueness up to inversion. These results concern exact returns. They do not imply attraction, exclude higher periods or identify a native oscillator phase.

For the static SRG pair, `split_diameter` gives R²−X² = ab. `carried_pair` preserves R = 247/500 and locates balance at q = 7/5. `layer_product` proves that the observer's two independent exact iterates from a/√(ab) and b/√(ab) have product one at every natural step for positive a,b. The carry and iteration are separate operations.

## Signed grid

[SignedGrid.lean](TriOctagon/SignedGrid.lean) uses `TriOctagon.SignedGrid` for the January 1×1 and 1×2 experiments. Its definitions follow [SRG Signed Grid Reachability §§2, 6–10](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_SIGNED_GRID_REACHABILITY/publication/v0.1/manuscript/SRG_SIGNED_GRID_REACHABILITY_v0.1.tex#L81) and the [Signed grid observer](../notebook/TriOcta_Lab/web/atlas-srg.js). Both gains are arbitrary positive reals. Each initial site can be any real number.

The lower floor is u = exp(−10), the ceiling v = exp(10), the positive capture width f = u − 10⁻⁶ and h(x) = tanh(x)/10. The `stencil` identity counts the repeated neighbor twice. Site 1 therefore receives p(x,y) = 13x/18 + 5y/18 + h(x). Swapping the arguments gives site 2. On a singleton p(x,x) = x + h(x).

`positive_floor` and `negative_floor` give the exact intervals (0,f] and [−f,0) before compression. Zero remains zero. The proofs include the gap, the ceiling and unequal inputs when deriving necessary conditions.

| Theorem | Second output sought | Largest second gain | Sufficient intermediate |
| --- | --- | --- | --- |
| `singleton_iff` | u | f / (u + h(u)) | u |
| `same_iff` | (u,u) | f / (13u/18 + h(u)) | (u,0) |
| `opposite_iff` | (u,−u) | f / (4u/9 + h(u)) | (u,−u) |

The gain bounds include equality. Sign reversal gives the other orientations by `step_neg`. The formal proof constructs each required intermediate directly from a small first input. At gain m₁ choose q = f/(10m₁). Use q on one site, (q,−q) for opposed signs, and ((13q + 18h(q))/5,−q) for the same-sign target. In the last input the second precompression cancels exactly. This suffices without invoking a smooth inverse on arbitrary grids.

At gain 1 the empty neighbor receives 5u/18. Both outputs land at u. The next step exceeds u at both sites, while an opposed pair remains on the floor. See `gain_order`, `unit_handoff`, `above_floor` and `perturbations` for the exact comparison and the observer’s ±10⁻¹² f controls. This is an existence and continuation calculation on small signed grids. Sampling frequency, a historical gain schedule, a learned memory system and global inversion on larger grids are outside these statements.
