# When does independent work fix the scale?

[Calibration](TriOctagon/Calibration.lean) follows the [observation equations](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/06_observation.tex) and extends the ratio calculation in [Switch](TriOctagon/Switch.lean). The result describes identifiability inside the proposed model. GM01:OPEN-01 and GM02:GM02-O1 remain open physical questions.

## All solutions of the two-row inverse problem

Assume zero baseline mass. Write a > 0 for the mass coefficient, k for the signed moment coefficient and S > 0 for the storage scale. Each trial starts at neutral storage, has a nonzero known load η, measured gain s, and known row (j, l) with the gravitational and magnetic constants absorbed. Its balance is

    η (a² j + k² l) + 4 S s (s − 1) = 0.

Assume one fit exists and the two rows have nonzero determinant. The theorem `complete` gives every other fit, and proves the converse. For some c > 0 it must be

    a′ = c a,     S′ = c² S,     k′ = ± c k.

The proof recovers both ratios, chooses c from the mass ratio and uses the positive store to cancel the remaining common factor. The converse substitutes either sign into both equations. A singular pair of rows may have additional ambiguities.

## What one independent measurement changes

For a measured **weighted loaded** work difference w and its associated gain s, impose w + 4 S s (s − 1) = 0. The witness fit must satisfy this third equation. For s outside {0,1}, `identifies` proves that exactly the fits with a′ = a, S′ = S and k′ = ±k survive. A work value computed using the unknown fitted parameters cannot supply independent evidence.

There are two different limits.

* At either excluded gain, `blind` reduces the work equation to w = 0 for every S.
* For every positive absolute work perturbation d, target error M and neighborhood width δ, `instability` finds a gain strictly between 1 and 1+δ where changing w to w−d raises the inferred S by more than M, for every w. This concerns the inverse formula at fixed gain. It does not assert that a particular physical apparatus realizes those gains.

The calculation neither observes an external carrier nor determines which physical clock or backreaction law to use.
