# What fixes a response?

The following results concern separate mathematical models. The comparison depends on which measurements and constitutive laws are specified. Run `lake build TriOctagon.ResponseProbe TriOctagon.LoopScope`.

## Frozen test in a prescribed smooth field

[GM01](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM01/GRAVITY_AND_MAGNETISM.md#L193) specifies a test energy. With fixed mass \(m\), external fields \(\Phi,H\), location \(x\) and moment \(a\), let \(U=m\Phi(x)-a\cdot H(x)\). For an instantaneous displacement \(v\) and rotation \(\dot a=\omega\times a\), [SmoothResponse](TriOctagon/SmoothResponse.lean) proves

\[
-\dot U=F\cdot v+\tau\cdot\omega,\qquad
F=-m\nabla\Phi+\nabla(a\cdot H),\qquad \tau=a\times H .
\]

The gradient holds the test moment fixed. [ResponseProbe](TriOctagon/ResponseProbe.lean) proves that measurements for all these variations uniquely identify that force and torque. `posed` applies directly to the [smooth solution](NEWTON.md) for a finite ensemble at any test point. Smooth supports may overlap.

For a calibrated acceleration \(z\) satisfying \(mz=F\), replace the coefficient in the gravitational force by \(p\) and the inertial coefficient by \(r\). Matching both work and response identifies \(p=r=m\) when \(\nabla\Phi\ne0\) and \(z\ne0\). `degeneracies` gives both exceptional cases. At a zero gradient, the work cannot distinguish passive masses. At zero acceleration, the inertial mass drops out. The calibration and mechanical laws remain external assumptions in GM01:EXT-02.

## A passive loop has two separate gaps

[GM05 §5](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/05_scope.tex) leaves a source of work and a receiving law unspecified. [LoopScope](TriOctagon/LoopScope.lean) strengthens the [one-step tests](BINDINGS.md) for GM05:C21.

* Even if a recorder keeps the whole incoming signal, a triad updated independently by \(F\) follows \(F^n(q)\) for every input. No decoder of its entire trajectory alone can distinguish two different messages in that setting.
* An added law that sends the successor to its negative when the sensed signal is nonzero agrees in silence and leaves each one-step axial record unchanged. It changes the registered state whenever the successor is nonzero. This is a witness of ambiguity. The sign represents the same common-phase class.
* If the baseline already balances, the empty signed benchmark launch needs additional work \(270750001\,L a^2/40000000000000000\), strictly positive for \(L>0\) and \(a\ne0\). If either of two accounts can cover this cost, a whole interval of different nonnegative allocations balances identically, even at fixed initial funds.

These results leave the actual donor and any receiving feedback law open. [The separate switch tests](CARRIERSWITCH.md) examine the existing RX, WT and PHASE candidates.
