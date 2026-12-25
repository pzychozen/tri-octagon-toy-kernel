# Causal history observation and its finite-window adjoint

[WT-01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/03_observation.tex#L19) and [WT-02](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/03_observation.tex#L64) concern an observation of a prescribed history. These modules use the namespace `TriOctagon.History`. They introduce no receiver loading, feedback or native update.

## Reading the time coordinate

A history in Lean has one L² time slice at almost every source position s. An output has one such slice at almost every labeled observation point X. This order lets the proof translate time before integrating in space. All time slices live on ℝ. History data on [−Θ,T] can be extended by zero and the observation window is projected to [0,T]. The causal theorem shows why arbitrary choices outside the required history interval leave the observed output unchanged.

* [TimeSlices.lean](TriOctagon/TimeSlices.lean) proves `entry_value` and `entry_norm`. Each slice translates by θ = d(X,s)/c, applies the registration Aₛ and scales by a/d(X,s). Translation is an L² isometry, and clipping to the window cannot increase the norm.
* [TangentRead.lean](TriOctagon/TangentRead.lean) supplies the actual four-coordinate registration (p,r) ↦ (p,r v) for any unit tangent v. `tangent_adjoint` recovers the two dual coordinates by keeping the scalar and projecting the other three onto v. `shifted_test` uses that projection at u+θ and gives zero outside the test window.

## Spatial assembly and clearance

[SpatialIntegral.lean](TriOctagon/SpatialIntegral.lean) constructs the spatial integral as a bounded real linear map between L² spaces of Hilbert-valued slices. `history_L1` supplies the square-root measure factor by Cauchy–Schwarz. `formula` gives the almost-everywhere integral of the slice operators and `pairable` proves integrability for the Fubini interchange.

[Retarded.lean](TriOctagon/Retarded.lean) specializes this construction to finite measures μ on the source and ν on the labeled observation geometry, with totals L and M. The `Optics` inputs are positive T, c, δ and a, isometric Aₛ, δ ≤ d(X,s) ≤ cΘ and joint almost-everywhere strong measurability of each translated slice action on L² inputs in both directions. `clearance_bound` gives

\[
\lVert K\rVert \le \frac{a\sqrt{LM}}{\delta}.
\]

The result has no time-length factor. `causal` proves that histories agreeing from −Θ through a cutoff minus δ/c have equal observations through that cutoff, almost everywhere. It permits zero extension of the source history and does not presume a bounded evaluation functional at one spacetime point.

## Future tests and past work

`future_value` in [TimeSlices.lean](TriOctagon/TimeSlices.lean) translates the whole-line pairing explicitly. The adjoint reads the test at u+θ and drops it if this time falls outside [0,T]. `assembled_adjoint` in [SpatialIntegral.lean](TriOctagon/SpatialIntegral.lean) interchanges the two spatial integrals. `adjoint_formula` and `same_norm` in [Retarded.lean](TriOctagon/Retarded.lean) identify the resulting Hilbert adjoint and prove equality of operator norms.

[Prehistory.lean](TriOctagon/Prehistory.lean) proves `adjoint_support` inside [−Θ,T−δ/c] and `early_window` for T ≤ δ/c. The bounds may be sharpened by supplying the tight geometric delay limits. `prehistory` splits the dual work exactly into negative and nonnegative input times. A zero nonnegative-time contribution alone cannot be used to drop the negative-time term.

## Scope

The measurability and geometry premises must be instantiated for the chosen observation set. The proofs concern the slice representation and its a.e. Hilbert-space identities. They leave the identification with smooth pointwise representatives, density, the narrow-bump point-evaluation counterexample and the separate positive-measure witness of noncausality for long windows outside this formalization.
