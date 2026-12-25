# kernel_torment v0.1

Minimal reconstruction of the functional historical three-node TriOcta core,
using the completed kernel_TO Phase-1 records as its specification. This is
behavior preservation, with no physical interpretation or geometry coupling added.

## Use

Python 3.12 with NumPy is sufficient. The validated NumPy version is pinned in
requirements.txt. Run from C:/TORMENT/TRIOCTAGON_new (the package's parent):

```python
import numpy as np
from kernel_torment import ModelParams, ModelState, TriOctaPhaseLockModel

params = ModelParams()
state = ModelState(np.array([1 + 0.2j, 0.4 - 0.3j, -0.2 + 0.5j]))
model = TriOctaPhaseLockModel(params)
model.step(state, dt=0.1)  # Mutates state; returns None.
```

The caller supplies Omega. Construction does not refresh initial readouts.
ModelParams retains all fourteen recovered core parameters and their defaults.
ModelState retains all eleven historical fields, including unchanged z_mem.
Parameters and arrays remain mutable, and supplied objects are retained by reference.

## Ordered behavior

1. Compute the nonlinear/forcing/coupling baseline from old Omega.
2. Apply simultaneous harmonic-3 phase synchronization to that baseline.
3. Add optional complex Gaussian noise, then rebind Omega.
4. Advance phi_index, t, then step.
5. Overwrite z, Z_macro, Z_chiral, then Z_vec.
6. Compute cycle_stage, then identity_state.

dt advances time only; gamma controls the z envelope only. The counter defaults
to modulo 12. Neither the clock nor downstream readouts feed the Omega map.
The exact zero-lambda branch returns its input unchanged; otherwise synchronization
uses NumPy angle, including its signed-zero behavior. No Paper-A Arg_0 convention
is substituted. Z buffers are updated in place. No validation, clipping,
normalization, transactional rollback, or implicit seed is added.

Positive omega_noise_sigma consumes two length-three draws from NumPy's global
standard-normal stream, real first and imaginary second. External np.random.seed
controls that stream when reproducibility with noise is desired. Noise is off by default.

The optional helper J_eff is available from kernel_torment.diagnostics and is
never imported or called by the core. Readout independence has the historical
ordinary-buffer scope: deliberately shared writable buffers retain alias effects.

## Validation and scope

From C:/TORMENT/TRIOCTAGON_new, using a Python environment with NumPy installed:

```powershell
python -B -m unittest discover -s kernel_torment/tests -t . -v
```

The complete focused suite passes 36 tests. See
[VALIDATION.md](C:/TORMENT/TRIOCTAGON_new/kernel_torment/VALIDATION.md)
for formulas, provenance, limits, file inventory and counts.

This package contains the core step and partial-update helpers only. Historical
run/history logging, external searches, Golden replay, LF/seed worlds, RSB,
Patch39, rendering and physics-kernel constructions remain outside this package.
Their omission is the K2 scope boundary, not a judgment about their historical role.
kernel_TO source was neither inspected nor executed for K2; no protected system was modified.
