# Positive inputs and information in a snapshot

Run `lake build TriOctagon.PositiveRay TriOctagon.Snapshot TriOctagon.MeasureRay` from `lean`.

## One deterministic update of the strength-pattern family

[PositiveRay.lean](TriOctagon/PositiveRay.lean) · [Strength Pattern Identifiability](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/STRENGTH_PATTERN_IDENTIFIABILITY/v0.1/source/SPR01_STRENGTH_PATTERN_IDENTIFIABILITY_v0.1.tex#L135) · [Geometry-Attached Observation Retention](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GEOMETRY_ATTACHED_OBSERVATION_RETENTION/v0.1/source/SGO01_GEOMETRY_ATTACHED_OBSERVATION_RETENTION_v0.1.tex#L190)

**TriOctagon.PositiveRay** starts with the [native update](TriOctagon/Native.lean) at $\varepsilon=1/20$, $g=1/5$, $\lambda=1/30$ and unit wells. For input $(a,2a,a)$, `native_output` derives the signed output

$$
w(a)=\frac{a}{20}(25-a^2,34-8a^2,25-a^2).
$$

Every prestage argument is zero or $\pi$, including the assigned argument at zero. The harmonic kick therefore vanishes. The readout statements below concern $a>0$.

| Readout | Lean results |
|---|---|
| Signed raw values | `raw_inverse` gives $a=10(8w_A-w_B)/83$. |
| Normalized coherence | `normalized_coherence` connects the real matrix to $ww^\dagger/I$. `coherence_inverse` recovers $a$ using $t=\rho_{BA}/(2\rho_{AA})$. `exceptional` recognizes $a=5$ by $\rho_{BB}=1$. `coherence_identifies` covers both cases. |
| Populations | `population_ambiguity` exhibits $2$ and $\sqrt{382/85}$. All three populations match. Their $AB$ coherences are $21/443$ and $-21/443$. |
| Intensity | `intensity_difference` proves a strictly positive divided difference in $a^2$. `intensity_bijection` gives exactly one positive solution at every positive intensity. `area_axial_zero` proves that all signed areas and both axial components vanish. |

This is an inverse on the specified one-dimensional family with fixed coefficients and channel order. Conditioning under noisy measurements is a separate question.

## Snapshot of an arbitrary complex triad

[Snapshot.lean](TriOctagon/Snapshot.lean) · [Complete-record fibres](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GEOMETRY_ATTACHED_OBSERVATION_RETENTION/v0.1/source/SGO01_GEOMETRY_ATTACHED_OBSERVATION_RETENTION_v0.1.tex#L310)

In **TriOctagon.Snapshot**, the exact record uses $H=ww^\dagger$ for its real and negative-imaginary fields, plus quadrature accounting, signed areas, the axial vector, $\Gamma$, intensity and squared magnitudes. Other algebraic duplicates are determined by these fields. Floating residuals and constant metadata fall outside the model.

`accounting` and `record_iff` show that two records agree exactly when $H$ and $\beta=w^Tw=Q_x-Q_y+2ih$ agree. A common unit multiplier $c$ preserves $H$ and multiplies $\beta$ by $c^2$.

- `sign_pair` and `nonzero_pair` give exactly the two distinct states $w,-w$ when $\beta\ne0$.
- `phase_circle` gives the entire common-phase circle when $w\ne0$ and $\beta=0$.
- `singleton` gives only the origin at zero.

## Fixed extraction from an equal-radius lens

[MeasureRay.lean](TriOctagon/MeasureRay.lean) · [Measurement M20–M25](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/MEASUREMENT_AND_CHIRAL_DRIFT/v0.1.1/measurement/manuscript.tex#L330) · [Fixed product preparation](PRODUCT.md)

**TriOctagon.MeasureRay** holds the extracted vector $v$ fixed. The lens convention uses $r>0$, $0\le d\le 2r$, $q=d/r$, $\theta=\arccos(q/2)$ and $G(q)=\sqrt{(2\theta-\sin(2\theta))/\pi}$. The prepared output is $G(q)v$.

`derivative` and `gain_strict` establish strict decrease of the gain over the closed ratio interval. For $v\ne0$, `equal_ratio` and `fixed_fibres` prove that outputs agree exactly on positive scaling rays, including coincidence and tangency. `attainable` gives the closed segment from zero to $v$. The gain is the specified mathematical convention. The proofs do not establish a physical aperture response.
