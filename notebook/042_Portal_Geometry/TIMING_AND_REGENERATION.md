# 042 addendum · Predicting the clock and recovering a turn

**24 December 2026** · [Research 042](README.md) · [Supplied questions](originals/Research_042_Addendum_for_Codex.md) · [Experiment](timing_reset.py) · [Lab guide](../TriOcta_Lab/PORTAL.md)

**The timing rule selected the most accurate copy in every comparison. A single reset erased the directional difference in the memory variable. During free evolution B rebuilt a smaller difference from its remaining oscillator state.** Both results are specific to the March historical portal and the prepared cases below.

## Clock alignment

One counter update advances the counter angle by $2\pi/12$. The triple-angle forcing advances by $\pi/2$. B’s saved state waits until the write finishes, so the forcing phase gap is $(W+k)\pi/2$. Before scoring either message, choose

$$
k_* = 4 - (W\bmod 4),\qquad k \in \{1,2,3,4\}.
$$

The rule predicts a match of the forcing phase. It requires no knowledge of the turn direction. Precise recurrence of the rest of the state is a separate observation. The four-tick relationship resembles the third-harmonic clock in Research 037. The advancing counter and A’s complex phase are separate variables here.

### Absolute error of the reference at lag 256

Each cell gives **median / maximum** of $|M_{\rm copy}-M_{\rm unturned}|$ where $M$ denotes z_mem. Bold marks the predicted age. Values are rounded to three significant figures. [Full precision](alignment_scores.csv) · [Trial records](alignment_trials.csv)

| W | Age 1 | Age 2 | Age 3 | Age 4 |
|---:|---:|---:|---:|---:|
| 62 | 1.45e−10 / 5.45e−10 | **0 / 5.55e−17** | 1.45e−10 / 5.45e−10 | 8.62e−11 / 6.83e−10 |
| 63 | **0 / 5.55e−17** | 1.45e−10 / 5.45e−10 | 8.62e−11 / 6.83e−10 | 1.45e−10 / 5.45e−10 |
| 64 | 1.45e−10 / 5.45e−10 | 8.62e−11 / 6.83e−10 | 1.45e−10 / 5.45e−10 | **0 / 5.55e−17** |
| 65 | 8.62e−11 / 6.83e−10 | 1.45e−10 / 5.45e−10 | **0 / 5.55e−17** | 1.45e−10 / 5.45e−10 |

The unique minimum followed **2, 1, 4, 3**, giving total gaps 64, 64, 68, 68. Each W uses 3 donor offsets × 4 receiver offsets × 4 starting times = 48 comparisons against the unturned twin. The two signs share the same reference, so they count once for choosing the best age. Across the 192 comparisons, the predicted age won all 192. A difference from the minimum no larger than 16 binary64 machine epsilons (3.55e−15 absolute) counted as a tie. There were no ties for first. Equal rounded values among the other ages are shown as such.

**Direction recovery came second.** Both ±0.025 rad turns were tested under each condition. Predict positive for $M_B-M_{\rm copy}>10^{-9}$, negative below $-10^{-9}$ and unresolved inside the closed interval. All 16 cells returned **96 correct, 0 unresolved and 0 wrong**. The twin played no role in that decision. Here the accuracy of the reference reveals a timing effect that binary direction accuracy misses entirely. Results at other delays, thresholds or preparations need their own checks.

![Four durations and four ages in the lab](../TriOcta_Lab/PortalClock.png)

## Regeneration under full disconnection

Use W = 64 and the same 96 signed cases. At the cut, remove A, set gain and mutual force to zero and keep B’s own throat spring at 0.30. The unturned B experiences the same schedule. Reset means substituting the twin’s memory at that instant, which zeroes the turn-dependent difference in M. It does not assign a literal zero to the whole variable. Lag 0 is measured after substitution. Lags 1–256 are sampled after each free update.

| Lag | Intact correct | Reset once correct | Once unresolved | Reset every tick correct | Reset M and Ω once correct |
|---:|---:|---:|---:|---:|---:|
| 0 | 96 | 0 | 96 | 0 | 0 |
| 1 | 96 | 0 | 96 | 0 | 0 |
| 2 | 96 | 81 | 15 | 0 | 0 |
| 3–138 inclusive | 96 | 96 | 0 | 0 | 0 |
| 139 | 96 | 95 | 1 | 0 | 0 |
| 225 | 96 | 1 | 95 | 0 | 0 |
| 226–256 inclusive | 96 | 0 | 96 | 0 | 0 |

The remaining cases in the last two columns were all unresolved. The one-reset median absolute difference peaked around 4.84e−9 at lag 23 and reached 5.08e−10 at lag 256. The window with all signs readable lasted 136 consecutive free updates. The decoder uses the same threshold as above with the disconnected twin as reference.

Repeated replacement occurs **before** each update. A small new contribution is still measurable immediately afterwards. Its maximum across all trials and lags was 9.72e−10, just below the selected threshold. A lower threshold changes its readability. The lab exposes that choice.

![Correct directions and signed differences after one reset](../TriOcta_Lab/PortalReset.png)

### What actually writes the difference back?

Let $u=J/(1+|J|)$ and let Δ mean B minus its unturned twin. After a single reset $\Delta M_0=0$. The historical memory update gives

$$
\Delta M_\ell=0.01\sum_{j=1}^{\ell}0.99^{\ell-j}\Delta u_j .
$$

This independent sum matched the once-reset measurement to a maximum absolute difference of 3.51e−16 across 96 cases and 257 samples. With the incoming gain removed, the oscillators evolve independently of the shell and M. Resetting M leaves their small differences intact. Repeated substitution removes the accumulation term and leaves just $0.01\Delta u_\ell$ at each observation.

I added a fourth control that also replaces B’s complex oscillator vector once at disconnection, while preserving B’s shell, velocity, counter and remaining state. Memory then agrees exactly with the twin for the entire experiment. The shell still differs. In the once-reset branch, the fixed negative shell sign rule gets 96/96 at lag 1 but only 7/96 at lag 3, with 89 reversals. At the same tick the memory rule gets 96/96. The choice of observable and delay matters.

This establishes regeneration of a detectable directional difference from surviving state. The numerical trace is smaller than the intact one. The intervention and scoring use a twin, and the full state was never erased. Autonomous recall after loss of every carrier remains open. The tests use deterministic trajectories without added noise.

[Every signed memory and shell difference](regeneration_trials.csv) · [Per-lag scores, medians and ranges](regeneration_scores.csv) · [Run log](timing_reset_log.txt)

## Reproduction

From this directory in Command Prompt, activate the existing environment with `conda activate torment` and run `python -B timing_reset.py`. The script imports the unchanged historical engine and checks the intact branch against all previous disconnection checkpoints through lag 256. The supplied addendum’s SHA-256 is `1421637f4ae72f75cd9fc1c74db22e436fb79cd77dabfe690063910ebce4ce19`. The live browser model uses an independent implementation. Values at machine precision can differ across runtimes.
