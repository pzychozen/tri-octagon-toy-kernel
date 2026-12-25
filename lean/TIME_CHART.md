# WT-03 · From measured geometry to a single forward trajectory

Run `lake build TriOctagon.GlobalTransport`. All declarations below are under `TriOctagon.Driven`. This extends [two-way exchange](DRIVEN.md) with the [spatial maps and travelling states](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/05_transport.tex#L6) and proves existence, uniqueness, continuity and storage conservation from the [forward theorem](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/SPATIAL_WORK_CAUSAL_TRANSPORT/publication/v0.1/sections/06_evolution.tex#L11).

## What the theorem quantifies over

[TransportSystem.global_transport](TriOctagon/GlobalTransport.lean) takes a circle of period L > 0 with its length measure, a second-countable σ-compact metrizable Borel receiver space with finite positive mass M, and a static `SpatialJoin.Data`. These data supply a strongly measurable unit tangent, a measurable separation d bounded below by a strictly positive clearance, and a nonnegative observation gain. The speed is positive. The theorem works for any such data, without assuming a particular embedding, a spatial inverse or an upper bound on d.

Initial states are arbitrary finite-energy endpoint states and two independent travelling L² profiles. `Prepared` requires both profiles to vanish almost everywhere outside the allowed time-to-arrival interval (0,θ] at each label, where θ = d/speed. This representation uses remaining travel time θ−ξ on the outward line and ξ on the return line. The half-open endpoint convention has no effect on the L² classes.

The site coefficients use [exchange energy coordinates](CIRCLE_EXCHANGE.md). In particular the carrier is in orthonormal characteristic coordinates and the far state is √β_G ζ. The far load equation in physical coordinates requires β_G > 0. The abstract energy-coordinate equations also make sense for other real coefficients. The theorem concerns exchange only.

## How the proof works

* [DoubleIntegral](TriOctagon/DoubleIntegral.lean) constructs `DoubleIntegral.interchange`, the onto linear isometry between joint L² and time-indexed L² of spatial L². Slices are defined almost everywhere. Scalar distances establish strong measurability, Fubini gives the norm, and density of simple functions gives surjectivity. The spatial measure is s-finite and separable, the time measure finite, and the fibre a complete separable real Hilbert space.
* [TimeChart](TriOctagon/TimeChart.lean) uses the inverse isometry and zero extension on (0,h] to construct `Charts.first`. The theorem `Charts.local_chart` proves that clipping in time commutes with the chart. This connects the boundary signals to the characteristic formulas.
* [SpatialJoin](TriOctagon/SpatialJoin.lean) proves that `SpatialJoin.J` duplicates the carrier as Q(s)/√M isometrically. [SpatialReceiver](TriOctagon/SpatialReceiver.lean) constructs `Data.C` by duality. For observation gain a, `adjoint_ae` gives C*ζ as (a√M/d) times the scalar component and the tangent projection of the vector component. `lift_norm` proves the bound a√(LM)/clearance, and `weak_formula` gives the tested spatial integral for C.
* [TransportSystem](TriOctagon/TransportSystem.lean) sets h = clearance/speed and connects both maps, the actual delay, and the time chart. `evolution` gives a unique infinite sequence of exchange steps. `in_transit` checks the support of each moving state.
* [ScheduledPath](TriOctagon/ScheduledPath.lean) glues the closed slabs at their common endpoints. [DrivenPath](TriOctagon/DrivenPath.lean) defines `Schedule.Follows` using the two site evolutions with L² boundary signals and both line motions on every slab. This predicate imposes neither energy conservation nor continuity of the assembled path. `full_path`, `follows_unique` and `full_work` establish these results, with uniqueness on the forward half-line.

At **every** t ≥ 0, the continuous state stays in the travelling support and half the sum of the four squared norms (near, far, outward line, return line) equals the initial storage. This includes intermediate times between slab endpoints.

This proof does not certify a particular six-arc embedding or its clearance. It leaves the paper's additional bounded-set Lipschitz dependence on initial data and the separate C¹ upgrade for the driven x and old z components outside the global theorem. The native kernel is unchanged.
