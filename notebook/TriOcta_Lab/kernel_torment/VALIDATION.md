# KERNEL TORMENT K2 — v0.1 validation

Created 2026-09-21 in C:/TORMENT/TRIOCTAGON_new/kernel_torment.
The target was absent before work and was created with an exclusive directory
creation operation. All K2 writes are confined to this new directory.

**Result: 36 tests passed, 0 failed.** The requested minimal core is implemented.
No unresolved behavior-affecting ambiguity was encountered in this scope.

## Evidence and meaning of parity

Primary specifications:

- [Phase-1A exact static trace](C:/TORMENT/TRIOCTAGON_new/reconstruction/archaeology/kernel_TO_phase1a/KERNEL_TO_PHASE1A_3NODE_STATIC_TRACE_v0.1.md), sections 3–7, 9, 11 and 12.1.
- [Phase-1A independent review](C:/TORMENT/TRIOCTAGON_new/reconstruction/archaeology/kernel_TO_phase1a/KERNEL_TO_PHASE1A_CLAUDE_INDEPENDENT_REVIEW_v0.1.md).
- [Completed assignment index](C:/TORMENT/TRIOCTAGON_new/reconstruction/archaeology/kernel_TO_phase1a/six_file_assignment_index.json) and [state ledger](C:/TORMENT/TRIOCTAGON_new/reconstruction/archaeology/kernel_TO_phase1a/state_ledger.json).
- [Phase-1 closeout](C:/TORMENT/TRIOCTAGON_new/reconstruction/archaeology/kernel_TO_phase1_closeout/KERNEL_TO_ARCHAEOLOGY_PHASE1_CLOSEOUT_v0.1.md), core summary and preservation boundaries.

PASS means agreement with this frozen specification, supported by the focused
tests and recorded-expression checks. Historical source was not opened, imported
or executed. No live side-by-side comparison with kernel_TO was performed, and
no claim is made about other historical versions or excluded workflows.

An AST comparison found matching statements for all 39 recorded model assignments
through the core step, all 11 state-field declarations and all 14 parameter-field
declarations: **64/64**. This check compares expression syntax without source
locations; it alone does not establish control flow. The tests separately exercise
branching and mutation order. Scalar test oracles evaluate the documented equations
without calling implementation helpers. Dyadic fixtures permit exact chiral and
J_eff assertions; trigonometric comparisons use small floating tolerances.

The five reused record hashes remained unchanged. Initial hashes are in
reference_hashes.json; counts and check results are in validation_metrics.json.

## Formulas and conventions implemented

Let O be old Omega; vector products below are componentwise unless indicated.
The baseline is evaluated in the recovered order:

```text
g_eff = p.g if g_override is None else float(g_override)
nonlinear = eps * O * (k_vals - abs(O)**2)
coupling = g_eff * L.dot(O)
X = O + nonlinear + delta_vals + coupling
L = [[-2,1,1], [1,-2,1], [1,1,-2]]
```

No dt factor is inserted. The forcing is not multiplied by eps or dt.
For exactly zero lambda_phase, synchronization returns X itself, before any
cast, shape check or phase extraction. Otherwise:

```text
X = asarray(X, complex128).reshape(3)
r = abs(X); a = angle(X)
d[i,j] = a[j] - a[i]
a_new = a + lambda_phase * sum(sin(3*d), axis=1)
Y = r * exp(1j*a_new)
```

All three phases update simultaneously, with the diagonal included in the sum.
There is no custom zero-angle repair. Missing lambda_phase falls back to 0.0.

```text
sigma = float(getattr(p, "omega_noise_sigma", 0.0) or 0.0)
if sigma > 0:
    noise = standard_normal(3) + 1j*standard_normal(3)
    Y = Y + sigma*noise.astype(complex128)
state.Omega = Y
```

Noise uses the global NumPy stream, real draw first. No sqrt(dt) or 1/sqrt(2)
scale, model-owned RNG or automatic seed is introduced.

Next, phi_index advances modulo d24_steps; t increases by dt; step increases by 1.
All following readouts use the resulting Omega, phi_index and time:

```text
kappa = float(norm(Omega))
rho = kappa / (1.0 + kappa)
theta = 2*pi*phi_index/d24_steps
lock = p.theta_lock if theta_lock_override is None else float(theta_lock_override)
z = lambda_vp*rho*cos(3*(theta-lock))*exp(-gamma*t)
Z_macro = [z*cos(theta), z*sin(theta), z]
Z_chiral = [Im(conj(O2)*O3), Im(conj(O3)*O1), Im(conj(O1)*O2)]
Z_vec = z_alpha*Z_macro + z_beta*Z_chiral
cycle_stage = int(sum(kappa > kappa_thresholds))
offset = 1 if z > 0 else (2 if z < 0 else 0)
identity_state = (3*cycle_stage + offset) % 9
```

The chiral expression uses one-based indices and equals Re(Omega) cross Im(Omega)
algebraically. It is implemented as the historical conjugate products. Equality
with a differently evaluated floating cross product is not claimed bit-for-bit
for every input. z is assigned as a Python float; Z buffers are slice-written in
macro/chiral/blend order. The blend uses fresh local arrays even when output
buffers are aliased. z_mem is neither read nor overwritten by the core.

Threshold equality is not a crossing. Unsorted/duplicate thresholds remain
unmodified. Both signed zeros and NaN z take identity offset 0. Parameters,
input arrays and L retain their historical mutability. No input guards,
finite-value repair, or exception rollback were added.

Defaults are eps=0.05, g=0.2, delta_vals=complex zeros, d24_steps=12,
phi_step_per_iter=1, lambda_phase=0.001, lambda_vp=0.618, gamma=0.577,
theta_lock=0.244, omega_noise_sigma=0.0, z_alpha=1.0, z_beta=0.5,
kappa_thresholds=[0.2,0.5,0.9,1.3,1.8,2.3]. The default k triplet is:

```text
H(a,b) = abs(a/b-b/a)/sqrt(a*b)
phi_g = (1+sqrt(5))/2
h1 = H(sqrt(3),phi_g); h2 = H(pi,e); h3 = H(phi_g,e)
base = h1 if h1 != 0.0 else 1.0
k_vals = array([h1/base,h2/base,h3/base], dtype=float)
```

Python math constants and operations reproduce the documented default factory.
The unused alternate factory modes are outside K2. gamma remains the literal
0.577. The separately requested diagnostic is
J_eff = Im(O1*conj(O2)*O3); the core never imports or calls it.

## Tests and runtime

Runtime: Windows, Python 3.12.14, NumPy 2.3.5. No installation or changes to
kernel_physics or its environment were needed. The final complete suite command was:

```powershell
Set-Location 'C:/TORMENT/TRIOCTAGON_new'
& 'C:/Users/Notandi/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe' -B -X utf8 -m unittest discover -s kernel_torment/tests -t . -v
```

The output is retained in test_results.txt. There are 36 unittest test methods:
19 equation/behavior tests and 17 compatibility/order tests. Subtests are not
counted as separate tests. No broad scans or historical code execution occurred.

Coverage includes baseline forcing/coupling; simultaneous synchronization on
the baseline rather than old Omega; amplitude preservation; zero-strength
object identity; signed-zero phase extraction; complex128 conversion; dt and
gamma separation; counter wrapping; full update/write order; post-update
readouts; cross product and blend; non-feedback; pure J_eff; noise timing,
scaling, global-stream consumption and seeded repeatability; noise-off repeatability;
defaults; array aliasing; strict classifiers; unchanged z_mem; override casts;
missing optional fields; partial updates; and nontransactional late failures.

## Files and size

LOC means physical Python source lines, including comments, docstrings and blank
lines. Implementation: **197 LOC** (159 nonblank). Tests including scalar oracle:
**472 LOC** (406 nonblank). Total Python: **669 LOC**. No generated dependencies
are included in these counts.

| Created file | Purpose | Python LOC |
|---|---|---:|
| __init__.py | Public core exports and version | 8 |
| state.py | Eleven mutable state fields | 23 |
| params.py | Fourteen parameters and default factory | 48 |
| core.py | Ordered recurrence, synchronization and readouts | 109 |
| diagnostics.py | Optional isolated J_eff helper | 9 |
| tests/__init__.py | Test package | 1 |
| tests/_oracle.py | Independent scalar equation oracle | 37 |
| tests/test_core.py | 19 behavior tests | 208 |
| tests/test_contracts.py | 17 compatibility/order tests | 226 |
| README.md | Usage, compatibility and exclusions | — |
| requirements.txt | Validated NumPy version | — |
| reference_hashes.json | Five unchanged specification records | — |
| validation_metrics.json | Assignment matches, size and test results | — |
| test_results.txt | Final complete suite output | — |
| VALIDATION.md | This report | — |

Fifteen files were created. Nothing in kernel_TO, kernel_new, production TORMENT
or kernel_physics was inspected or modified for K2. All reused inputs were the
completed archaeology records. No historical PDFs or speculative research were opened.

No requested core behavior remains unreconstructed. Deliberate buffer aliasing,
external parameter/L mutation, and NumPy error/rounding behavior retain the
documented scope limits. This package intentionally does not supply historical
run/history orchestration, metadata/logging, parameter searches, Golden workflows,
LF/seed worlds, RSB, Patch39, rendering, Paper-A rings or physics geometry. It is
not a replacement for those larger historical workflows.

```ini
KERNEL_TORMENT_V0_1_CREATED = YES
CORE_OMEGA_PARITY = PASS
PHASE_SYNC_PARITY = PASS
STATE_ORDER_PARITY = PASS
Z_READOUT_PARITY = PASS
NO_READOUT_FEEDBACK = PASS

TESTS_PASS = YES
TEST_COUNT = 36

KERNEL_TO_MODIFIED = NO
KERNEL_NEW_TOUCHED = NO
PRODUCTION_TORMENT_TOUCHED = NO
PHYSICS_KERNEL_MODIFIED = NO
```
