# Can the proposed mass stay on one shell?

[GM01, field dictionary](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/02_fields.tex) chooses m = b + a I, with b ≥ 0 and a > 0. [MassTest](TriOctagon/MassTest.lean) tests compatibility with the [conditional mass shell](TriOctagon/MassShell.lean) at fixed positive K and c.

* For each positive m, q = (m c²/K)² works. Along a differentiable intensity path its rate is 2 m (c²/K)² a I′. This derivative concerns a differentiable input only.
* The native discrete step with the wells from [Readouts](TriOctagon/Readouts.lean) changes I by 1/50,000,000 for any phase coefficient. Every lifted boost fixes the product and its shell mass. If that mass agreed before the step, it falls short afterward by a/50,000,000. Two strictly ordered positive products fit the two states. One orbit cannot do both.
* For a test body with matched passive and inertial mass, m x = −m g + f fixes x = −g + f/m. Holding external g and f fixed, two distinct positive calibrations give the same acceleration exactly when f vanishes. In particular the compatible choices I and 2I cannot be separated by that gravitational test alone.

The last comparison fixes the external fields and non-gravitational force. Simultaneously rescaling the source of the external field would change the experiment. These results leave physical calibration, route selection, the field laws, and the identification of source, passive and inertial mass as added premises. See also [static fields](STATICFIELD.md).
