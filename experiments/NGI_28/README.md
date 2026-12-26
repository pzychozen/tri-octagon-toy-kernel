# NGI 28 · When should the inner clock break rhythm?

[Open Offbeat locally](Offbeat.html) · [Implementation](attention.py) · [Fitted values](bins.csv) · [All policies](attention.csv) · [Paired differences](paired.csv) · [Withholding on 512 pairs](transfer/README.md)

**The inner observer learned when to change one reading while the outer clock kept its cadence.** A direct calculation did slightly better. The largest failure occurred when the instrument got noisier without telling the learner. Regular outer measurements helped it recalibrate.

This is a model-based experiment. An external controller is given two candidate predictions for each allowed action and a noise estimate. It learns how much information a measured discrepancy usually buys. It does not invent the candidates or infer the entire environment from raw oscillator state. The sensor experiment, the separate omission experiment and the [NGI 27 spring](../NGI_27/README.md) are distinct. The native kernel stays unchanged.

## Try it

Open the local HTML file. The first example compares 8 and 3,080 turns. Both hands land on the same point at every regular sample and at every permitted shift in the starting menu. Select **Allow ⅕ tick**. The inner hand now has a useful move. Change to 8 and 15,368 and even the new action fails. Only one scalar enters the learner. The full velocity gap is a diagnostic. No claim depends on the displayed bars.

## Why this test is difficult

The outer clock keeps the reference schedule of 257 times $j/256$, including both ends. The inner observer has one designated reading at an index drawn from 32 through 255. It can keep that reading, delay it by half, a third or a quarter interval, rotate the readout by 120°, or shrink the measurement coordinate by 0.84. Exactly one scalar is read in every arm. The two observer budgets remain fixed. All interventions cost 0.10 bits in the chosen objective. The steady option is free. No physical motor energy equivalence is assumed.

With two possible windings $W$ and $W+256k$, moving a reading to $(j+a/b)/256$ adds a relative phase of $k(j+a/b)$ turns. For reduced $a/b$ the two positions still match exactly if and only if $b$ divides $k$. For denominators 2, 3, 4 this leaves every multiple of 12. A fifth changes that to 60. [Formal arithmetic](https://github.com/pzychozen/navier-stokes-three-pins/blob/92d29b6/ThreePins/ReturnSurvey.lean) and [the vector experiment](https://github.com/pzychozen/navier-stokes-three-pins/blob/92d29b6/analysis/offbeat.md) cover this distinction. A scalar projection can hide further differences.

The observations use eight equally probable families. Two hypotheses within each family have equal prior probability. The controller sees the predicted scalar gaps divided by the estimated noise. It never sees the family, realized hypothesis, grader, or the results of unchosen actions.

* Five families use the [smooth ABC flow and 047 path](https://github.com/pzychozen/navier-stokes-three-pins/blob/92d29b6/analysis/torus_spin.md) with $k=1,2,3,4,12$ and either helicity. The regular observable is the y component. A sixth family uses $k=1$ and a gain of 0.025 before detector noise.
* A projection test uses $u=(\pm e^{-0.1t}\sin z,0,0)$. Measuring y always fails. A rotated pin can see x.
* A scale test measures $u=(0,\pm e^{-6.4t}\sin(8z),0)$ around a different ring at $z=\pi/4$ with time compressed by 64. Its ordinary signal vanishes. Resizing the radius and height exposes the difference. Both shears are exact periodic solutions with viscosity 0.1. These are prescribed sensing tasks, not effects created by force feedback.

## What was learned

For noisy reading $x$ and predicted means $a,b$ with shared Gaussian deviation $s$, the log odds of the second hypothesis are

$$
\ell=(x-(a+b)/2)(b-a)/s^2 .
$$

The observer computes $p=1/(1+e^{-\ell})$. In training it selects one non-steady intervention uniformly. It updates a 14-bin table indexed by $|a-b|/s$ using only the realized reduction $1-H_2(p)$ in binary entropy. It uses 131,072 independent trials. The reward signal is its own change in uncertainty. The noise scale is uniform from 0.12 to 0.44. Training base windings are 2, 4, 8, 12 and 16. Two independent tests of 65,536 cases each use 3, 7, 11, 13 and 17. New windings test transfer within the same family of supplied models.

For each test the controller takes the highest expected gain after cost, resolving ties in menu order. The evaluator uses the actual hypothesis to compute $1+\log_2 p_{\mathrm{true}}$ minus cost. An unchanged fair guess scores zero. A confident error can score far below zero. Reported accuracy gives ties half credit. The matched control permutes the exact action list. A strong numerical control integrates the equal-prior Gaussian information with 80-point Gauss–Hermite quadrature and moves only if worth the price.

| Rule | Net bits I | Net bits II | Moved I |
|---|---:|---:|---:|
| Steady | 0 | 0 | 0% |
| Best single shift, one third | 0.1357 | 0.1358 | 100% |
| Matched action shuffle | 0.0535 | 0.0513 | 70.97% |
| Maximum separation | 0.4587 | 0.4553 | 87.88% |
| Fitted table | **0.4727** | **0.4697** | 70.97% |
| Direct Gaussian calculation | 0.4738 | 0.4710 | 70.84% |
| Fitted table with additional fifth | 0.5659 | 0.5680 | 83.31% |

The measured advantage comes from matching actions to the situation and declining low-value readings. No advantage over the numerical model was established. The fifth is an additional available action. It was introduced after examining the original menu. In test I, all 7,940 twelvefold cases stayed put in the original menu. With the fifth, 7,226 used it. That family's accuracy rose from 50% to 87.70%.

## When certainty is misleading

In the first test, tripling the true noise without updating the model raised apparent information from 0.5424 to 0.5851 bits while earned net score fell from +0.4727 to **−0.9806**. With a deliberately reversed label map it fell to −10.9771. In this symmetric model, swapping labels leaves the unconditional observation distribution unchanged. No confidence threshold authenticates that map.

The outer clock has a second job. For its first 32 regular samples the predicted means coincide. Under the stipulated sensor model subtracting this known mean gives pure noise. The replay draws those residuals directly, before the adjustable index, then uses their root mean square to replace the assumed deviation in both the action selector and likelihood. This calibration uses the same detector scale throughout a trial. Under triple noise the corrected scores were **+0.1325 and +0.1341**. Under ordinary noise calibration cost a small amount of accuracy in the net score. Unknown common drift or a wrong shared mean could invalidate this estimator.

## What transferred to the actual exchange recordings?

A [separate test](transfer/README.md) used 512 recorded clock pairs across 12 settings each. On the later opportunity a single local return excluded a synchronized ordinary donor recording 66 times in 3,083 eligible settings, with zero false declarations on the paired playback controls. The sign filter retained all 66 by testing only 301. The test has no certificate if the remote pole is unknown, and a wrong sign caused 23 false replay declarations. This is selective identification against one replay rule. It is not proof of sender identity or of a profitable intervention. These are not results of applying the fluid learner to clock data.

The [Lean module](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/main/lean/TriOctagon/InnerSurvey.lean) proves the missing-letter logic, ambiguity and score identities. Its regret bound assumes a uniform calibration error. The scripts test the fitted model separately.

## Reproduce

Use Python with NumPy. Open Offbeat.html offline. The rounded table is embedded. The separate replay uses the sibling NGI 27 directory.

~~~cmd
conda activate torment
python -B attention.py
cd transfer
python -B omission.py
~~~

Add --write to regenerate CSVs. The [example rows](examples.csv) record the standardized gaps used for the first 256 decisions in each test.
