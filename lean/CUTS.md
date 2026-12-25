# Two signed cuts of one periodic carrier (INT-02)

[Short-arc proposition](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_INTENSITY_AND_CONDITIONAL_CARRIER_CROSSINGS/publication/v0.1/manuscript/geometry.tex#L78) · [Lean source](TriOctagon/CutBalance.lean) · namespace `TriOctagon.CutBalance`

The registered finite host-notch contact circles come from [PairedGap](TriOctagon/PairedGap.lean). They are conditional centerlines. Neither the central broken boundaries nor the native update law supply the field used here.

### Exact registration

`selected` identifies the paper’s positive-y median, indexed by the opposite folded panel 1. The other panel indices describe the two rotated candidates. The proof uses width one. For upper and lower signs \(\sigma=+1,-1\), respectively,

\[
s_\sigma=R\big(\pi-\sigma\arctan(2/\sqrt3)\big).
\]

- `short_arc` orders the cuts in the first circuit and proves their separation is less than half the circumference.
- `cut_angles` and `cut_geometry` evaluate the circle and its arclength derivative at those exact parameters. `outward_orientation` verifies the normals point away from the center-side half-space.
- `signed_cut` evaluates the scalar flux times the normal projection of the tangent. The upper contribution is \(-j(s_+)\), the lower \(+j(s_-)\). Their instantaneous signs need not match.

### Work on the intervening arc

`ClassicalData` uses jointly continuously differentiable real fields \(p,r\), a spatially continuous source and the two C1 equations. `derivative_inside` justifies moving the temporal derivative through the finite spatial integral. `arc_derivative` combines [local balance](TriOctagon/CarrierWork.lean) with the spatial fundamental theorem of calculus. `short_arc_balance` integrates again in time, giving

\[
E_{\rm arc}(t_1)-E_{\rm arc}(t_0)
=\int_{t_0}^{t_1}\left(\int_{s_+}^{s_-}p g\,ds-P_{\rm out,+}-P_{\rm out,-}\right)dt.
\]

The inner integral is restricted to the arc. Substituting the full periodic source work would generally change it.

`strong_derivative` and `strong_balance` separately work in a real inner-product space, intended as spatial \(L^2\) on the arc. They require the restricted evolution with endpoint traces satisfying the integration-by-parts relation. For integration, the energy is continuous on the closed time interval, evolution holds throughout its interior and the right side is integrable. Construction of Sobolev traces or of solutions with only almost-everywhere time derivatives is outside this module.

Run `lake build TriOctagon.CutBalance` from the Lean directory.
