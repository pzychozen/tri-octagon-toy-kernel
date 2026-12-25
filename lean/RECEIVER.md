# One aligned control and the displaced receiver

[Coaxial](TriOctagon/Coaxial.lean) uses the [aligned circular pair](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/01_coaxial.tex#L49). For source and rim angles $\phi,\theta$, the tangent dot product is $\cos(\phi-\theta)$. The squared distance is $a^2+b^2+z^2-2ab\cos(\phi-\theta)$. Positive radii and $z\ne0$ guarantee clearance.

A pair of integration angles separated by $\pi$ has opposite cosine signs. The positive term has the smaller denominator. Integrating the pair proves a strictly positive factor multiplying the signed source current. Both Cartesian tangent integrals vanish at the center. Rotational symmetry makes the rim tangent measurement independent of the sampling angle, with the factor $2/b$ linking it to the signed reading.

[Receiver](TriOctagon/Receiver.lean) distinguishes this control from the [three-source test](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/04_receiver.tex#L1). The cyclic frame sends $(x,y,z)$ to $(z,x,y)$, preserving dot and cross products. The body center is at $O+(R-wK_c)e_z$, and the receiver circle is centered at $O+Re_z$ with positive normal $e_y$. The exact launched component along that normal is $57\alpha/400000$. The single-sample conclusion from the coaxial control does not apply here.

## Travel time

The [latest arrival](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/04_receiver.tex#L115) proof represents the disk as the convex hull of its rim. For every source point, every closed ball containing the rim also contains the disk. An attained rim maximum therefore serves as the disk maximum. Nothing forces the minima to agree.

With zero prehistory, all sampled histories are zero before the first possible arrival. After the latest delay $\tau$ and a strict wait, every point within distance less than $c_e(t-t_0-\tau)$ of the disk also sees the held plateau. At intermediate times the history matters. A first possible arrival need not produce a nonzero aggregate.
