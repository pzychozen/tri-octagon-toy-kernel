# Normal variational dynamics

[Paper A §§7.1–7.4](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_A/publication/paper_A_publication.md#L257) separates a linear growth test from nonlinear attraction. Build these results with `lake build TriOctagon.DeckVariation TriOctagon.TransientWitness`.

## Regular periodic inputs

[DeckVariation](TriOctagon/DeckVariation.lean) takes a three-channel orbit of positive period with nonzero prestages and lifts it to the twelve-site ring. The real derivative exists by `smooth_step`, using the normalized product where the principal argument might jump. The derivative commutes with the shift by three. Consequently it preserves the kernel of the four-term deck sum, the full transverse space. No independent complex invariance of the paired characters is assumed.

`normal_derivative` identifies the derivative of every iterate on that space with the ordered product of the restricted Jacobians. `stable_orbit` bounds this product at every within-period offset by a common geometric envelope after a finite transient when the period growth radius is below one. `unstable_orbit` gives exponential growth of the operator norms at period boundaries above one. Neither conclusion classifies nonlinear attraction.

[Floquet](TriOctagon/Floquet.lean) takes the growth radius to be the limit of the nth roots of the norms of operator powers. `complex_radius` identifies this with the spectral radius in a complete complex operator algebra. The native restriction uses a real operator space. The proof does not construct a complexified matrix for that restriction or certify the sampled Floquet multipliers. For period one the product is the single Jacobian, by `one_step`.

## Neutrality and transient amplification

[NeutralDecay](TriOctagon/NeutralDecay.lean) uses the exact native branch with zero wells, graph coupling and phase kicks. The derivative at zero is the identity. For positive ε and every small input satisfying ε|xᵢ|² < 1, the orbit tends to zero. At a nonzero site, `algebraic_rate` proves √(2εn) |xᵢ(n)| → 1 by averaging increments of the reciprocal squared radius. A site initially at zero remains there.

[TransientWitness](TriOctagon/TransientWitness.lean) contrasts that branch with ε = 0, where all inputs are fixed despite the same derivative. It also gives a separate two-dimensional Euclidean example with spectral radius zero and operator norm at least two. This example explains the logical distinction. The reported period-two numerical observation and sampled parameter region remain numerical evidence.
