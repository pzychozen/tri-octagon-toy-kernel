# The invariant phase interval

[Arc.lean](TriOctagon/Arc.lean) supplies the dynamical premises stated in
[the reconstruction guide](BEARINGS.md). Run `lake build TriOctagon.Arc`.
The namespace is `TriOctagon.Bearings`. The [article's setting](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PHASE_RECONSTRUCTION_AND_STATIONARY_SUPPORT_AXES/publication/v0.1/manuscript/setting.tex)
specifies ε = 1/10, g = 1/60, λ = 1/300 and k = (999/1000, 1, 1001/1000).
Each amplitude lies in [9/10, 11/10] and all three ordinary phase lifts
fit in one interval [a,b] of width at most π/12.

## What keeps the update inside

* `coeff_bounds` bounds the radial self term after collecting the diagonal
  part of the graph. For every allowed radius its coefficient is positive
  and its magnitude lies between 88701/100000 and 312103/300000.
  `stage_bounds` projects onto each input channel's direction. Every
  neighbour contributes at least (9/10)(1/2)/60 to this projection since
  the phase difference is at most π/12. The triangle inequality bounds
  contributions above by (11/10)/60 each. This proves the required amplitude
  bounds with a deliberately conservative lower estimate.
* `stage_nonzero` and `stage_arc` show that the three prestages are nonzero
  and admit lifts in the same interval, including its boundaries. The proof
  resolves the argument after rotation into the lower endpoint's frame.
* `pair_lifted` recovers the harmonic sine directly from ordinary lifts,
  including across principal-argument cuts. `sine_slope` applies the mean
  value theorem to bound the slope between 3√2/2 and 3 on this interval.
* Write r = √2/200 and T for the sum of the three prestage lifts.
  `angle_lower` and `angle_upper` bound all synchronized lifts by
  a + r(T − 3a) and b − r(3b − T). The resulting interval is nested and
  its width is (1 − 3√2/200)(b − a). This is `nested_arc`.
  `phase_invariant` combines this fact with preservation of amplitude
  during synchronization.

## Consequences

`phase_inputs` proves the full hypothesis structure used for PHASE-01 and
PHASE-02. `exact_history` and `exact_overlap` require only initial membership
in the declared domain. `exact_nonidentity` proves a difference between
the actual overlap angle and the canonical anchor increment for the specified
witness with no remaining premises. These are exact mathematical results
for the fixed tuple. They do not certify floating-point trajectories or
establish amplitude convergence for other parameters.
