# WT-03 · Two-way transport in exchange time

The [closed model](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/05_transport.tex#L99) adds two delay lines and a receiving field to [reciprocal exchange](CIRCLE_EXCHANGE.md). The [forward theorem](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/06_evolution.tex#L11) concerns exchange only. This is a **partial** formalization. Run `lake build TriOctagon.ChannelMotion`. All files use the namespace `TriOctagon.Driven`.

## Driven endpoints

[DrivenSite](TriOctagon/DrivenSite.lean) solves in a moving frame with free group U, zero-work perturbation J and bounded observation P. For a supplied input b in the Hilbert space of square-integrable signals on a slab of length h, the lab-frame perturbation and output are

\[
J(y)-P^*P y+\sqrt2 P^*b,\qquad a=\sqrt2 P y-b .
\]

`Site.balance` gives the pointwise work identity used to invoke the [forced-slab existence theorem](SLABS.md). `Site.exists_evolution` and `Site.unique` construct the whole path and the reflected signal. `Site.endpoint_work` proves that the squared state norm plus outgoing squared signal norm equals the corresponding incoming sum.

[DrivenDynamics](TriOctagon/DrivenDynamics.lean) proves the Duhamel formula, path continuity, absolute continuity in the moving frame and the integrated work identity up to any intermediate time. At the near end `sending` uses the concrete circle exchange, with P given by the spatial isometry applied to the decoded carrier and scaled by κ. `sending_damping` yields the −κ² carrier term. At the far end `receiving` uses the energy variable √β ζ and P = C*/√β. `receiving_rhs` recovers β ζ′ = √2 Cc − CC*ζ for β > 0. The receiving path is absolutely continuous, with no inverse or contraction hypothesis on C.

## Positive delays and startup

[DelayQueue](TriOctagon/DelayQueue.lean) stores line data by time remaining until arrival. An incoming slab is already determined before either site is solved. `Delay.advance_valid` and `Delay.advance_work` preserve the admissible history subspace and its exact storage balance. [ExchangeLink](TriOctagon/ExchangeLink.lean) connects each site's output to the opposite site. `global_steps` constructs a unique infinite sequence of slab endpoints, `histories` identifies both histories and pending remainders, and `conserved` proves total storage at every step. `coupled` in DrivenDynamics specializes this to the near and far sites above.

[ChannelShift](TriOctagon/ChannelShift.lean) and [ChannelHistory](TriOctagon/ChannelHistory.lean) derive the delay action on joint label/time L² for an s-finite label measure and a measurable travel time θ ≥ h > 0. `Channel.shear` proves preservation of the product measure. `Channel.startup` identifies the admissible line exactly with future arrivals supported on 0 < t ≤ θ. This is where initial line profiles enter, expressed in arrival time. `Channel.arrival` gives the a.e. arrival formula with initial data and the delayed inflow at t − θ. The two directions have independent initial profiles.

[ChannelBalance](TriOctagon/ChannelBalance.lean) clips each square-integrable signal at time t. `Channel.within_storage` proves storage conservation for every t on a slab by counting the incoming prefix and the departures already made. [ChannelMotion](TriOctagon/ChannelMotion.lean) recenters these histories in remaining travel time. This preserves the norm. `motion_start` and `motion_end` identify the exact states passed across slab boundaries. `motion_continuous` assumes a Borel R₁ label space with locally finite, inner-regular product measure as specified there. It proves strong continuity of these moving L² histories. `characteristic` establishes the moving-state formula almost everywhere in remaining travel time. `remains_in_line` checks that the state vanishes outside the allowed time-to-arrival interval at each label.

## Remaining hypotheses

The spatial duplication J is supplied as a linear isometry and C as a bounded linear map. The `First` parameter is an onto linear isometry from a time slab of V-valued L² signals to joint label/time L² supported in that slab. For the intended geometry this is the Fubini identification with zero extension. `LocalChart` adds compatibility with clipping in time for the pointwise characteristic formula. The code does not construct that chart or derive J and C from the paper's spatial measures and kernels. A generic onto isometry alone need not preserve local time.

The infinite run is indexed by slabs, with continuous within-slab paths and matching endpoints. No single global time parametrization, full preparation-Lipschitz estimate, or C¹ proof for the forced native and old-receiver coordinates is asserted here. The result is conditional on the specified spatial and time identifications. No exchange law is added to the native map.
