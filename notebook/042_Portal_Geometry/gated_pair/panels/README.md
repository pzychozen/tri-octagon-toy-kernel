# Can the three existing panels return a retained phase?

**A reset inner pair recovered all 1,024 signs after 4,096 disconnected updates in each clean cohort.** This required a joint reading of the outer faces. The three directions already exist. The assignment of the two face amplitudes to a shared measurement and the broadcast back to the inner pair are new experimental rules. The original 042 portal remained blind to the late signal.

[Lab guide](../../../TriOcta_Lab/PORTAL_GATE.md) · [Question and proposed comparison](Research_042_044_Late_Return.md) · [Original return study](../return/README.md) · [Scores and margins](scores.csv) · [Noise](noise.csv)

![Three directions and return scores](../../../TriOcta_Lab/PanelReturn.png)

## What the geometry gives

The existing cubes already contain the faces (6, 5, 3) and (1, 2, 4). The ordered horizontal panel normals on the folded 043 mesh are $(-\sqrt3/2,1/2)$, $(0,-1)$ and $(\sqrt3/2,1/2)$. Write their unit complex representations as $n_k$ and use panel 0 as the reference. Then $w_k=n_k\overline{n_0}$ gives $1,\omega,\omega^2$ with $\omega=e^{2\pi i/3}$. The folded mesh supplied these vectors numerically. Reversing the order exchanges the two nonzero angles.

The [outward face coordinates](../mirrored/README.md) give another derivation of the weights. The normal of face A points down the axis and B's points up. A spatial turn by $\theta_k$ between panel directions thus changes their local reference directions by $-\theta_k$ and $+\theta_k$. **If the complex states are expressed relative to these panel directions**, the coordinate changes are $e^{+i\theta_k}$ on A and $e^{-i\theta_k}$ on B. Removing the common factor leaves $e^{-2i\theta_k}=e^{i\theta_k}$ at the three sampled directions, since $3\theta_k$ is a whole number of turns. This equality is special to the three directions. The calculation uses the two outward frames on the actual mesh. A common rotation of the mesh leaves the weights fixed.

The conditional step matters. We register the two complex frames at panel 0, preserve the existing complex convention and let them contribute coherently. Spatial inversion alone does not grant that coupling. A shared frame rotation on both faces cancels and gives the panel 0 control. The same complex data are never conjugated a second time.

## Which operations already existed?

* The [v4.0 mapper](../../../TriOcta_Lab/v40/dual_tetra_mapper.py) embeds a trajectory in a throat and returns the two sets of vertices. It has no joint optical output.
* The [dual-tetrahedral fields](../../../TriOcta_Lab/observations.py) take one complex triad and project it in two opposed directions. At unit offset and the reference wavelength their weights give the two nontrivial Fourier rows. At zero offset they give the balanced row. The original program uses one input triad across both views.
* The [historical SRG replay](../../../TriOcta_Lab/srg_replay.py) already has this three-column Fourier detector. It normally acts along the corridor index and sums powers across helicities. Its flip stage can mix the two complex helicities within a corridor before power. Those helicities have no automatic identification with the two 042 outer triads.
* The [original two-link rule](../../../TriOcta_Lab/web/portal-return.js) exports a bounded norm and proximity separately for each donor. An independent whole-face rotation preserves both. The gate decides when this rule runs.

No existing route examined combines these specific independent 042 face sums and feeds the result back. One way to implement the new assignment with the old Fourier operation is to feed one row $(a,b,0)$ to the detector, keeping its raw scale. Reordering the outputs to center, positive and negative angle yields exactly the three powers below. The [direct Python comparison](crosscheck.json) on 15,360 actual pre-return states agreed to within $7.11\times10^{-15}$ using the SRG matrix and $5.33\times10^{-15}$ using the optical functions.

## Measurement and return

With the three complex values on each face in the established order, define

$$
a=(z_6+z_5+z_3)/\sqrt3,\quad b=(z_1+z_2+z_4)/\sqrt3,\quad
u_k=(a+w_k b)/\sqrt3,\quad P_k=|u_k|^2.
$$

Expanding the square gives $3P_k=|a|^2+|b|^2+2\operatorname{Re}(\overline{w_k}a\bar b)$. Since the three weights and their squares each sum to zero,

$$
\sum_kP_k=|a|^2+|b|^2,\qquad
\sum_k w_kP_k=a\bar b,\qquad
\frac{\sqrt3}{2}(P_1-P_2)=|a||b|\sin D.
$$

The angle of the complex weighted sum recovers $D$ modulo a full turn. Across all stored states the maximum angular error was $1.00\times10^{-15}$ rad. No balanced amplitude approached the $10^{-12}$ cutoff. The minimum was 1.81846. Total-power conservation refers to this two-input Fourier measurement only. It supplies no energy accounting for the subsequent broadcast.

**New return rule.** Preselect panel 1. At each of the seven return samples compute $q=|u_1|$ from the two current outer sums and broadcast $\rho=q/(1+q)$ to both reset faces. Hold donor proximity at one. Each receiver evaluates its own existing gain $0.03p_r(\rho-0.5)$ and spring with its own shell state. The donor advances freely. The gate still decides availability. No message sign, fitted label, differential phase or comparison state is transmitted. A single panel is sufficient to distinguish these preparations. All three powers allow the independent algebraic phase check.

**Trial design.** Both inner faces send the same ±1% norm change. All four accumulators stay clamped to zero. Keep the earlier seven writes at 28.5°–31.5° and seven returns at 88.5°–91.5°, with 16, 113 or 4,096 free updates between. The 113-tick wait matches a constant 0.5° per tick. Longer and shorter waits prescribe the disconnected interval. Both inner triads are replaced completely by the message-independent neutral preparation before return. Counter schemes, preparation and interval fitting follow the [four-face protocol](../return/README.md). Replaying the original link matched the earlier CSV angles exactly.

For each clock, route, wait and stage, 256 paired starts calibrate a decision rule on clean samples. Freeze it for 512 held-out pairs and a new 512-pair repeat. Both signs of a pair stay together. The receiver decision uses only its current differential phase, separately at closure and after 256 more disconnected updates. Other measurements have their own diagnostic scores. No test angle or earlier bearing is used in fitting. Absolute margins are distances in the centered coordinate to the nearest visited decision cut. A balanced leaf or distance at most $10^{-12}$ is unresolved. A constant rule has no margin. A tie is worth half a point. The 1,024 decisions in a cohort come from 512 independent preparations.

## The causal test

At 4,096 updates the following counts held for **each** counter scheme, each test cohort and both inner readout times. Scores in this table use the original message labels.

| Return condition | Correct | Wrong | Unresolved |
|---|---:|---:|---:|
| Original two links | 0 | 0 | 1,024 |
| Broadcast one original norm, proximity 1 | 0 | 0 | 1,024 |
| Sum all powers before broadcast | 0 | 0 | 1,024 |
| Panel 0 or the same frame on both faces | 0 | 0 | 1,024 |
| Panel 1 or panel 2, separately calibrated | 1,024 | 0 | 0 |
| Historical flip on the two balanced inputs | 1,024 | 0 | 0 |
| Panel 1, random common rotation | 1,024 | 0 | 0 |
| Panel 1, exchange D only | 0 | 1,024 | 0 |
| Panel 1, erase D or block either direction | 512 | 512 | 0 |

For exchange only, the matched opposite-sign state supplies an intervention target $D'$. Rotate the two original triads by $\pm\operatorname{wrap}(D'-D)/2$ respectively. This leaves the local mean bearing, all magnitudes, within-face angles, shell variables and counters intact. Erasure uses target zero. The common-rotation control turns both by the same random angle. The ordinary return has no access to a matched opposite-sign state. For blocked outward contact the sign-independent receiver copy can be reused.

**All 1,024 decisions followed the exchanged phase** with the same frozen reader. The original portal still resolved none after exchange. At 16 ticks the decision instead followed the original sign even after exchange, consistent with the surviving amplitude signal. By 113 ticks the panel 1 response followed the exchanged phase. A score of 50% after blocking or erasure reflects guesses without useful sign separation. The original link's 50% at 4,096 reflects total abstention.

The old SRG flip comparison uses $|\cos(\beta)a-i\sin(\beta)b|$ with $\beta=0.244\pi$ and the same new broadcast. This is evidence that the three-direction construction is sufficient and that another existing coherent operation can work too. It does not establish a unique need for three panels.

## Where the signal is lost

For synchronized counters at 4,096 the median absolute paired gap was $4.919\times10^{-7}$ rad outside, $1.069\times10^{-7}$ in the first transmitted bounded amplitude, and $1.229\times10^{-11}$ rad inside after 256 further updates. The median absolute decision margin was $6.146\times10^{-12}$ and the minimum $6.143\times10^{-12}$ rad. For independent counters the corresponding margins were $6.146\times10^{-12}$ and $6.122\times10^{-12}$ rad. Eight sampled sign pairs were recomputed at 55 digits from the archived binary64 states before return. Their final paired gaps agreed to within $2.67\times10^{-15}$ rad. This checks the return calculation, not an infinite-time limit.

Panel 0 retains a small cosine dependence. Its initial scalar was distinguishable in the synchronized case, yet the median final inner gap was only $1.07\times10^{-14}$ rad. The reader abstained. The summed-power route loses the phase term algebraically. These are two distinct failure mechanisms.

| Independent Gaussian error applied to clean repeat | Synchronized | Independent counters |
|---|---:|---:|
| None | 100% | 100% |
| Per reset bearing, σ = 10⁻¹² rad | 99.90% | 99.90% |
| Per reset bearing, σ = 10⁻¹¹ rad | 66.11% | 55.32% |
| Final differential measurement, σ = 10⁻¹¹ rad | 71.09% | 63.04% |
| Per shared broadcast sample, σ = 10⁻⁷ in ρ | 79.25% | 72.51% |

The [noise table](noise.csv) gives counts at every level. Reset perturbations rotate the actual fresh triads. Measurement perturbations affect the last angle only. Broadcast errors are independent across samples, shared between receivers at one sample and clipped to the bounded range. These are separate single-draw sweeps with frozen rules. The clean result is numerically delicate. It establishes controlled sign recovery in this isolated model.

## Records and reproduction

[Mesh and identity checks](checks.json) · [Precision comparison](crosscheck.json) · [Original question](Research_042_044_Late_Return.md) · [All readers](../../../TriOcta_Lab/web/portal-panel-data.json) · [Source](../../../TriOcta_Lab/web/portal-panel.js).

Compressed pre-return snapshots for [synchronized](sync.jsonl.gz) and [independent](ind.jsonl.gz) counters contain the outer and reset states at all three delays. The [synchronized](sync_trials.csv.gz) and [independent](ind_trials.csv.gz) trial tables contain the 4,096-tick measurements, decisions and margins. IDs 0–255 are calibration, 256–767 are held out, 768–1279 are the new repeat. The repeat reuses the same displayed slots as the first test in the app. The original preparation seed is 42046097 and the repeat uses 42096071.

From TriOcta_Lab in Command Prompt, after the earlier return archive is available, run

~~~bat
conda activate torment
node tests\panel_study.mjs
python -B tests\panel_check.py
node tests\panel_checks.mjs
~~~

Append the running lab's port to the last command for the live mesh. The lab's browser test uses mode bridge. The native kernel and reference package are outside this experiment.
