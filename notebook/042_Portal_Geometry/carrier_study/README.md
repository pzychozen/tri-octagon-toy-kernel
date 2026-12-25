# 042 · What can rebuild B’s memory after disconnection?

[Interactive viewer](inspect.html) · [All 16 interventions](summary.csv) · [Fresh preparations](fresh.csv) · [Previous reset experiment](../TIMING_AND_REGENERATION.md) · [Portal notebook](../README.md)

**B’s relative magnitudes retained the turn direction after normalization. B’s total magnitude drove almost all of the recovery in its usual memory variable.** Those observations answer two different questions. We can read a relationship directly at disconnection, and we can ask how strongly B's own dynamics convert it back into memory.

![The ratio change separates the two directions. The norm alone closely follows full recovery. Relative magnitudes give a much smaller response of opposite sign.](carriers.png)

## What survived the reset?

I repeated the historical portal follow-up with one intervention at disconnection. Each case has an otherwise identical twin in which A never turned. I set B's explicit memory, shell, velocity and counter to the twin's values. I then kept only the selected parts of B's oscillators, taking every other part from the twin. Both incoming paths stayed off for all 256 subsequent ticks. Tick 0 is just after the intervention, when the memory difference is exactly zero.

The original decoder reads the sign of $\Delta M=z_{\rm mem}(B)-z_{\rm mem}(\mathrm{twin})$ when $|\Delta M|>10^{-9}$. A correct sign matches A's turn. Smaller values and equality are unresolved. The peak column gives the largest across-tick median of $|\Delta M|$ over the 96 signed cases.

| Kept from B | Peak median | Peak tick | Original decoder |
|---|---:|---:|---|
| Full oscillator state | 4.83823 × 10⁻⁹ | 23 | 96/96 at every tick 3–138 |
| All three magnitudes | 4.83823 × 10⁻⁹ | 23 | 96/96 at every tick 3–138 |
| Total magnitude alone | 4.83846 × 10⁻⁹ | 23 | 96/96 at every tick 3–138 |
| All phases | ≤ 5.28 × 10⁻¹⁶ | — | All unresolved |
| Relative phases alone | ≤ 3.06 × 10⁻¹⁶ | — | All unresolved |
| Normalized configuration, including common phase | 2.054 × 10⁻¹³ | 21 | All unresolved |
| Normalized configuration with common phase replaced | 2.054 × 10⁻¹³ | 21 | All unresolved |
| **Relative magnitudes alone** | **2.054 × 10⁻¹³** | **21** | **All unresolved** |
| Twin alone | 0 | — | All unresolved |

The phase bounds cover every sample, including individual cases. Across the complete 96 × 257 memory differences, the relative L² error against full recovery was **0.00470%** for total magnitude alone and **0.00000231%** for all magnitudes. All eight combinations carrying B's total magnitude gave the same perfect window. None of the other eight ever crossed the original threshold. The full oscillator result exactly reproduced all 24,672 memory differences in the [earlier one-reset record](../regeneration_trials.csv), which had retained B's own shell.

## One ratio was enough at disconnection

Write $r_i=|\Omega_i|$, $N=\sqrt{\sum_i r_i^2}$ and $s_i=r_i/N$. Then

$$
\ell=\ln(r_2/r_0)=\ln(s_2/s_0),\qquad
\widehat b=-\operatorname{sign}(\ell_{\rm cut}-\ell_{\rm before}).
$$

A positive turn **lowered** the ratio and a negative turn **raised** it. The log changes ranged in absolute value from 2.18 × 10⁻⁹ to 9.30 × 10⁻⁹. Using the 10⁻⁹ threshold on this observable gave **96/96** correct at disconnection and **96/96** on fresh preparations. Multiplying all magnitudes by any common positive factor leaves this ratio unchanged.

The reference matters. For this 64-tick write, the unturned twin returned to B's pre-turn ratio to recorded precision. One saved scalar therefore sufficed here. The final ratios for opposite turns overlapped across preparations. In the full free trajectory, only 48/96 ratio changes against the twin still cleared the threshold one tick later and none did at tick two. Read the ratio at the cut and the memory later.

## Why does the smaller response point the other way?

The original signed product separates exactly into scale, relative magnitudes and phase.

$$
J_{\rm eff}=N^3(s_0s_1s_2)\sin(\theta_0-\theta_1+\theta_2),
\qquad
M_{t+1}=0.99M_t+0.01\frac{J_{t+1}}{1+|J_{t+1}|}.
$$

The twin had negative $J$ in all these preparations. A positive turn reduced B's norm and increased the normalized product. Keeping only the norm change made $J$ less negative. Keeping only the new proportions made $J$ more negative. A negative turn reversed both effects. At the cut the median change in $J$ multiplied by turn sign was +1.075 × 10⁻⁷ for norm alone and −1.940 × 10⁻¹¹ for proportions alone. The first memory update uses the next oscillator state.

At tick 23, the median absolute memory change was **4.838 × 10⁻⁹** for the full oscillator state and **2.050 × 10⁻¹³** for proportions alone. The latter was about **23,600 times smaller**, with the opposite sign in all 96 cases. This also explains why norm alone slightly overshot the full response.

I chose a second, exploratory decoder after seeing the smaller trace. It reverses the memory sign and uses a 10⁻¹⁴ threshold. It recovered 96/96 on the original grid at ticks 1–207. With tick 23, sign and threshold fixed before testing the fresh grid, it recovered **96/96** there too. The original threshold resolved **0/96** of those fresh traces. In the [viewer](inspect.html), select **Inspect small response** to see this as 96 opposite signs. The viewer keeps the original sign convention visible.

## Could normalization or roundoff have created this effect?

* **Remove scale twice.** I transplanted just the norm and then removed it using the same factorization. The largest residual memory change was 2.22 × 10⁻¹⁶.
* **Set both norms to one.** Giving both branches a unit norm at the cut changed the operating point. The peak median fell to 2.25 × 10⁻¹⁴. At best, 87/96 cleared the exploratory threshold with opposite sign. Equalizing to the twin's actual norm is the primary comparison.
* **Check the arithmetic.** In a 50-digit calculation I used the stored oscillator components at the cut and the radial recurrence for exactly aligned phases. The largest measured twin phase spread was 7.78 × 10⁻¹⁷ radians. The largest disagreement with the ordinary engine over all 96 × 256 subsequent shape-only samples was 4.58 × 10⁻¹⁶ or less. This checks post-cut arithmetic, with the original double-precision inputs.
* **Keep removing total magnitude differences.** Proportions alone can produce a new norm difference on the next free tick. In an additional control I forced the norm to match the freely evolving twin before every evaluation of $J$ in the high-precision calculation. The opposite signal persisted in 96/96 at tick 23, with median magnitude 4.56 × 10⁻¹⁴. This repeated intervention changes the dynamics and is separate from the free runs.

The evidence supports a transient, reference-dependent trace in the relationships between oscillator magnitudes. Scale and proportions may encode the same influence. This experiment does not establish independent messages, retrieval from an arbitrary snapshot, tolerance to noise, learned weights or storage in a spatial cube. All results concern the historical Portal Geometry model. The application and native kernel are unchanged.

## Protocol and records

Each grid combines three donor offsets, four receiver offsets, four starting delays (0–3 ticks) and both signs of a 0.025 radian turn applied only to A. These are 48 paired preparations per grid, with deterministic evolution and no added noise. Each side had 500 independent settling steps followed by 3,000 connected steps before the delay. The turn was followed by 64 connected ticks. The fresh grid changes both sets of offsets within the same family.

| Grid | Donor offsets | Receiver offsets, using the preparation function's sign convention |
|---|---|---|
| Original | −0.044, 0.003, 0.047 | −0.052, −0.019, 0.018, 0.054 |
| Fresh | −0.053, −0.008, 0.056 | −0.047, −0.025, 0.009, 0.049 |

The 16 combinations use $\Omega_i=N s_i C D_i$, with $C=e^{i\theta_0}$ and $D_i=e^{i(\theta_i-\theta_0)}$. Add 1 for B's norm, 2 for its normalized magnitudes, 4 for its channel-0 phase and 8 for its relative phases. A zero bit takes the corresponding quantity from the unturned twin. The full state has mask 15. Masks 14 and 10 test both interpretations of normalized geometry.

* [At the cut](cut.csv) · [Ratio and product effects](relationships.csv) · [Free traces for selected cases and factors](memory_traces.csv) · [Per-tick scores](lag_scores.csv) · [Threshold sweep](thresholds.csv)
* [Precision control](precision.csv) · [Validation results](validation_log.txt) · [Summary metrics](metrics.txt) · [Signed contrasts](relationship_log.txt)
* [Complete numerical archive](traces.npz) contains **delta** indexed by trial, mask, tick and field, **fields**, **masks**, trial **params** (donor index, receiver index, delay, turn sign), **original** complex vectors (turned, twin, before) and **controls** (unit norm, scale removal).
* [Historical engine](../originals/portal_geometry.py) · [Preparation](../probe.py) · [Disconnection and previous protocol](../timing_reset.py)

To reproduce, open Command Prompt in **042_Portal_Geometry** and run the following. The first script checks the historical engine's digest and compares against the earlier memory record. Outputs stay in this study folder.

~~~bat
conda activate torment
python -B carrier_study\experiment.py
python -B carrier_study\summarize.py
python -B carrier_study\validation.py
python -B carrier_study\relationships.py
python -B carrier_study\plot.py
python -B carrier_study\viewer.py
~~~
