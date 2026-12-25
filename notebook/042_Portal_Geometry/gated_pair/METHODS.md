# Protocol and reproduction

[Findings](README.md) · [Original question](Research_042_044_Portal_Gate_Test.md) · [Historical source](../originals/portal_geometry.py) · [Gate calculation](../../TriOcta_Lab/web/inner-gate.js)

## Independent copy and timing

The experiment assigns the inner drawing to A and outer drawing to B. It creates two independent 042 states. The prescribed angle is independent of the sign. No native recurrence, real clock, mechanical force, torque or new feedback into the lab is assumed. The two shell coordinates named $h$ belong to the historical scalar model. They are distinct from the radii of the displayed cubes.

[Schedule source](schedule.mjs) uses the 043 stored finite mesh and the same JavaScript gate as the clock. Its normalized contact law reallocates resizing equally between cube and shell. The 24 directed arcs are checked on each of the three finite panels. The binary mask uses any strict crossing on panel 0, with the count checked on all three. Touches do not open the link. The [schedule](schedule.csv) includes later geometric openings to distinguish them from actual contact. At 0.84 tick $k$ has angle $28.5°+0.5°k$. Only $0\le k\le6$ are eligible. Lag zero is the state after update 6 and before any update at 32°. The post-cut function accepts B alone.

Each side starts from the historical radial seed and the corresponding original or conjugate phases. Independent common offsets are uniform on ±0.06 rad. Each side runs its selected local law for 500 steps with no spring, resets $h=\ln(\varphi)/2,\ v=0$, then settles for 3,000 uncoupled steps with the local spring. This differs from the old mutually coupled preparation. No earlier communication can identify a later sign. The four distinct counter residues are crossed on A and B in all 16 combinations. Advancing a D24 index by four leaves the triple-angle drive invariant. One 042 update is one tick, with no physical time calibration.

We clone each preparation into $-,0,+$ before changing A alone. The phase intervention multiplies all three complex values by $\exp(\pm0.025i)$. The separate norm intervention uses $1\pm0.01$. Sign assignments in [pairs.csv](pairs.csv) allow a randomized first-sign score. Every pair also receives the opposite sign and a zero trial in parallel. Both signs stay together in every split.

## Portal and local drive

For $H=\ln\varphi$, proximity $p_i=\exp[-2(h_i-H)^2]$ and $\rho_i=N_i/(1+N_i)$, the inputs to B are

$$
a=G\ 0.03p_Ap_B(\rho_A-0.5),\qquad f=G(-0.10)(h_B-H)p_A .
$$

A never sees B. The local spring $-0.30(h_B-H)$ remains active even when $G=0$. Closed steps bypass both donor computations. The three historical simultaneous oscillator updates use $k=(1,1.08,1.24)$, graph gain 0.2, onsite coefficient 0.05 and mean-phase correction 0.001. The bounded signed product is $j=J/(1+|J|)$ with $J=\Im(x_0\overline{x_1}x_2)$ computed after the oscillator step. The local shell drive uses the updated counter and norm plus one of the following contributions from the beginning of preparation.

| Code | Contribution |
|---|---|
| H | Historical $M'=0.99M+0.01j$ |
| Z | Zero throughout, no accumulated value or product drive |
| I | Instantaneous $j$ only, no accumulated value |

A two-letter condition gives sender first, receiver second. The shell velocity is updated by $v'=0.8v+0.05z-0.30(h-H)+f$, then $h'=h+v'$. No new scalar storage is inserted. The original reporting-only identity and cycle labels play no part. The historical 044 scalar receiver appears only in [its own re-run](044_control.json). Its 94.53% at lag 60 depends on explicit 0.98 retention, a different input and a 720-tick exposure. It is a positive control, not a comparable performance target.

## Controls

* The one-tick, three-tick, seven-tick, 14-, 28- and 64-tick writes sample a centered 3.4° span at the corresponding speeds. The historical phase case has median norm separation 4.58–6.18e−8 at the seven-step cut across A clock classes, rising to 1.17–1.29e−6 after 64 steps. This changes delivered dose. [Timing](timing.csv) preserves the two accumulated absolute input contrasts.
* The 67-step control turns A at −1.5°. The late mask passes steps 60–66 and the 30° shifted early mask passes steps 0–6. The early receiver then evolves alone for 60 ticks to the shared endpoint. Continuous and blocked versions use the same horizon. The lag in this table is counted from that common endpoint. The corresponding seven-tick case gives the early cut itself. These conditions change donor latency and time since exposure. They cannot isolate retention at equal input.
* The main seven-step always-open mask, held poses 28.5° and 31.5°, and angle sweep deliver identical inputs. Replaying the two actual incoming terms from each trial, without recalculating the geometry, reproduces the resulting state. Gain-only and mutual-force-only branches identify the two routes. Blocked and 0.78 closed controls leave all signs identical.
* The first cohort additionally replaces a source history by another preparation in the same counter cell and split, reversing half of those sign assignments. The later local decoder shuffles signs for half the fresh pairs per clock cell without changing the preparation. Trials are deterministic conditional on preparation. These are negative controls.
* The layout interventions use $(+\beta,0,-\beta)$ on B before the first contact. The primary +0.30 experiment computes the original inputs. The comparison layouts receive the same numeric gain and force at the same ticks. The arrangement sweep uses 128 held-out pairs. The mirrored and fixed-bearing checks use 512. [Substitutions](transplants.csv) use the first 128 test pairs, including four clock classes for each side. Restored components come from the matching unturned twin. Relative phase alone is anchored to channel 0. The common-phase isolation instead uses the argument of the sum. Swapping channels 0 and 2 after the cut can change the subsequent norm response of the relative-amplitude transplant. Swapping the channel coefficients as well restores the corresponding result to rounding precision.
* The separate [registration experiment](registration.py) uses independent new A offsets within ±0.001 rad, fixed B angle at baseline, and either independent or synchronized clock residues. A threshold per current B counter is fitted to clean calibration samples at lag 256. The same initial B phase jitter is applied to the two signs of each pair. For clamped B, a common rotation commutes with evolution and leaves both incoming quantities unchanged. The code checks an actual rotation before the write and applies the equivalent offset to the final angle in the sweep. The reader receives no history, although the calibration depends on this precise preparation.

## Decoding

1. The [linear readout](decode.py) fits a direction proportional to inverse within-class covariance times the difference of class means, with a $10^{-24}$ variance ridge and a midpoint threshold. It uses the 11 coordinates listed in [model.py](model.py). Clamped memory is constant. Variants restrict this to one measurement, subtract the time-matched unturned twin, or subtract a saved pre-write B evolved independently for the same number of updates. All reference variants are separate assisted tests.
2. I added a [local readout](local_readout.py) after seeing the linear results. It reuses only the first 256 calibration pairs, then tests 512 newly prepared pairs. It uses four unscaled coordinates $(N,\log(r_2/r_0),h,v)$ with $r_i=|x_i|$. The B counter residue and elapsed lag choose the calibration set. For each sign separately, find its four nearest calibration points and the minimum Euclidean distance to any of their six connecting segments. The signed margin is half the negative-class distance minus half the positive-class distance. The smaller distance wins. Both signs of the test pair are queried individually. No subtraction involving the test partner occurs. The ablations rerun this same rule on fewer coordinates.
3. Each absolute margin at most $10^{-12}$ is unresolved. Unresolved signs count one half. Table entries distinguish exact ties, unresolved, right and wrong. The 512 independent paired scores, bounded in [0,1], give a conservative two-sided 95% Hoeffding half-width of $\sqrt{\ln(40)/(2\cdot512)}=0.06002$. Bounds are marginal, conditional on fitted calibration and the counter design. They do not correct for selecting among many interventions. These are exploratory model experiments.
4. Readout noise is a single independent Gaussian draw per coordinate, sign and sample, with no retraining. The first cohort's assisted twin uses a separately noisy reference. Preparation noise uses a shared perturbation to B’s initial position and velocity for each sign pair immediately before the write. No assumption of observation noise during the actual evolution is made.

## Reproduce

Use Command Prompt from this folder. The numerical checks use the original 042 implementation alongside the experimental map. They never launch the main application.

~~~bat
conda activate torment
set OPENBLAS_NUM_THREADS=1
node schedule.mjs
python -B prepare.py
python -B study.py
python -B layout.py
python -B local_readout.py
python -B registration.py
python -B verify.py
python -B report.py
python -B audit.py
~~~

The offline browser check takes an empty temporary Firefox profile path as its argument. It only reads viewer.html and writes previews in that profile.

* [Model](model.py), [preparation](prepare.py), [write controls](study.py), [carrier substitutions](layout.py), [high-precision validation](verify.py), [report builder](report.py) and [browser check](check_viewer.mjs).
* [Prepared states](prepared.npz), [trial readouts and donor signals](trials.npz), [layout readouts](arrangements.npz), [fresh offsets](fresh.npz), [fresh margins](local_margins.npz) and [orientation test](registration.npz). NumPy arrays load without pickle. Trial axes are lag × pair × sign × feature. Inputs have tick × pair × sign × two fields. Source fields are bounded norm and proximity. Delivered fields are gain and mutual force. Paired raw contrasts in the CSVs use plus minus negative. The two columns named pairs_above_1e12 and pairs_above_1e9 refer to floors of $10^{-12}$ and $10^{-9}$.
* The [scalar cross-check](validation.txt) compares the original historical laws over four prepared pairs, the one-way write and all 256 free updates. Worst component discrepancy was below $6\times10^{-15}$. The independent 55-digit calculation restarts from binary64 preparations, so the precision claim applies to the subsequent write and tail. It does not certify the preparation or a true infinite limit.
