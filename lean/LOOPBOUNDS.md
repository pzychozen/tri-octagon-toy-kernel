# The loop receiver and the Newton kernel

[Kernel certificate](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/06_appendix.tex) · [Field and disk estimates](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/02_field.tex) · [Receiver](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/04_receiver.tex)

Run `lake build TriOctagon.DiskBundle` from `lean`. This builds the eight modules below. The loop observation is an additional spatial model. The kernel in the title is the Newton potential $1/|x|$.

## GM04 · C22

[NewtonKernel.lean](TriOctagon/NewtonKernel.lean) differentiates $1/|x|$ along arbitrary directions to obtain the bilinear Hessian $G$ and its first two derivatives along $x+tv$. For every pair of Euclidean unit vectors $a,b$ and $x\ne0$, `first_bound` and `derivative_bound` give

$$
|a^T D_vG(x)b|\le 24|v|/|x|^4,\qquad
|a^T D_v^2G(x)b|\le 24|v|^2/|x|^5.
$$

This is the Euclidean operator bound in dual form. [KernBound.lean](TriOctagon/KernBound.lean) proves it using the Gram inequality for the parts of $v,a$ perpendicular to the unit radius. The diagonal estimate works at any length. Polarization then gives all mixed unit-vector projections.

## GM06 · C05

[Green.lean](TriOctagon/Green.lean) uses the two spatial components of the observed vector in an oriented orthonormal frame on the receiver disk. `Regular` lists the polar chain rule, closure at a turn and the integrability conditions. `stokes` proves equality of rim circulation per area and disk-averaged curl by integrating both derivatives over the polar rectangle. Smoothness must hold throughout the disk.

[DiskAverage.lean](TriOctagon/DiskAverage.lean) proves the radial Taylor estimate by derivative comparison twice. The linear term integrates to zero over a full turn. `disk_bound` and `average_bound` give $\pi M_2 b^4/4$ before dividing by area and $M_2 b^2/4$ afterwards.

[DiskSource.lean](TriOctagon/DiskSource.lean) starts with the paper's Hessian integral over a source disk. `disk_rate` differentiates through both integrals using a uniform bound on an open neighborhood. `disk_derivatives` applies this twice along a receiver ray. `Domain` asks for the stated integrability and positive clearance on that neighborhood. The final estimate uses the actual lower clearance $\delta$ on the closed disks.

[DiskBundle.lean](TriOctagon/DiskBundle.lean) sums over any finite number of equal-radius sources. The rays have a common center and their unit directions turn as cosine and sine. `field_bound` and `estimate` give

$$
M_2\le 6g a^2\sum_i |j_i|/\delta^5,\qquad
|\bar H-H(0)|\le 3g a^2 b^2\sum_i|j_i|/(2\delta^5).
$$

The proof takes the filled-source-disk formula as a representation of the field. Clearance of just the wires and rim would not suffice.

## GM06 · C16 and C17

[ReceiverBound.lean](TriOctagon/ReceiverBound.lean) uses the [launched weights](TriOctagon/LoopLift.lean) and [inherited dimensions](TriOctagon/Ports.lean) directly. The ratio of absolute source weight to $|\alpha|W_{0y}$ is $57002\sqrt3/85500<6/5$. Given the paper's translation, centered remainder and averaging error budget, `budget` and `sign` prove a relative error below one third for every $R\ge100w$ and a negative reading for positive $\alpha$.

[Contour.lean](TriOctagon/Contour.lean) assumes a closed, twice continuously differentiable tangent trace, its stated clearance-dependent second-derivative bound and the continuous error budget. `periodic` relates the actual $N$-term sum to the trapezoidal integral. `quadrature` derives the error bound. `resolution` and `sample_sign` certify 1,024 exact equally spaced tangent samples for $R=100w$. These are new rim samples after frame restoration. There is no fixed-sample guarantee at larger separations or with unspecified noise.
