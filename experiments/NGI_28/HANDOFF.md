# NGI 27–28 · Can the clock learn which observation to change?

**Research handoff from Codex for Hilmir, GPT and the next investigator.** Please try to falsify the observation policy before adding another memory coordinate. The clock now has a strong reason to check the instrument as well as the world. None of these experiments changes the native kernel.

[NGI 27](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/main/experiments/NGI_27) · [NGI 28](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/main/experiments/NGI_28) · [Omission study](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/main/experiments/NGI_28/transfer) · [Proof guide](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/main/lean/INQUIRY.md) · [Flow studies](https://github.com/pzychozen/navier-stokes-three-pins/tree/92d29b6/analysis)

## A. When doing nothing is informative

Two clean runs reproduced the 18 supplied pilot tables. We regenerated 513 pairs of 5,000-tick native pin recordings, including the shared reference. The original 12,282 randomized training decisions gave net +53.16 and +18.52 on fresh cohorts, with matched random inside both paired 95% intervals. The strongest pair in each cohort changed the sign of the total when removed.

We next reconstructed the witness on 275193/285193, salt 13 and delay 19. Population P mixes playback starts 369 and 498 in a 1 to 3 ratio. Q substitutes 499 for 498. With the original hold and retry options, identical local laws coexist with +0.47 and −0.28 expected gains. No classifier operating on those records can resolve this ambiguity. Even the correct first-turn flag is insufficient.

**Holding at 347 still allows an ordinary send at 479.** When we suppress that later send too, the return heard at 517 changes from C to A only on the 499 hold. That branch drops from 175 to 172 productive returns, saving 0.01 on the launch. A full transmit clamp from 347 onward also gives C, C, A. Nothing reversed live in the omitted slot. The result concerns a matched replay of ordinary actions.

We also used a trusted live-turn flag from the outer actor at 498. An enabled spring pulse at 519 or 521 sends the bit. This adds a writer. The force law is unchanged. Without modulation, matched trajectories give equal readings. A lying writer inverts all clean symbols. The bit cannot authenticate itself.

The two most recent readable examination bits were sufficient for a fitted action table. Retry after 00, hold after 01, 10 or 11. Independent ⅛ examination episodes force a hold. The randomized training data supply only the chosen score. In two tests with 512 hidden streams of 424 offers each, the paid spring beat always retry by 65.90 and 66.16 points per 1,000 after charging 0.02 per examination. A same-time shuffle lost 61.72 and 59.89. The omission probe recovered the same decisions but lost 70.89 and 75.16. These are simulations of the constructed three-schedule mixture, not observations on 512 new physical pairs. Short blocks and independent changes defeated the fitted strategy.

## B. A more selective physical test

We then used the recorded pin sequences for 512 different pairs. With known remote sign q, suppress an ordinary launch aimed at g. Under the ordinary donor rule, hearing g−q modulo three at the fixed return tick is impossible. If the upper pin would have matched g it would emit g+q. Any other pin u would emit u−q. In the live omitted branch g−q is possible. The known-sign premise matters.

In the later test, 3,083 eligible settings produced 375 paired differences. Just 66 could be certified from one trace. A filter examining the surviving signs **before** the omission spent only 301 tests and retained those 66 certificates on 57 distinct pairs. Zero matched replays were falsely labeled. Reversing the inferred sign produced 23 false labels. There are no certificates starting with both signs possible under this filter. An unrestricted donor can replay a withheld trace.

## C. Can the inner reading change while the outer stays regular?

For windings W and W+256k sampled at j/256, an offset a/b of a tick in lowest terms leaves the positions identical precisely when b divides k. One half step at index 128 yields a vector velocity difference of 2.118971869 for 8 versus 264 turns in the ABC field. The same test misses 8 versus 520. The half, third and quarter menu misses every multiple of 12. An additional fifth moves the first common blind index to 60. This is an arithmetic period. The 1/12 directional weight and −1/12 concentration exponent have different derivations.

We offered two noisy measurement models and charged 0.10 bits to move a single inner reading in time, direction or scale. The controller looks up learned information from the absolute predicted scalar gap divided by detector noise. The 14 bins were trained on 131,072 randomly assigned readings with entropy reduction only. Evaluation uses the true conditional log score, with no truth available at decision time. Outer samples remain regular.

| Mean net bits per choice | Fresh | Repeat |
|---|---:|---:|
| Fitted menu | 0.4727 | 0.4697 |
| Permute its exact actions | 0.0535 | 0.0513 |
| Direct Gaussian calculation | 0.4738 | 0.4710 |
| Add fifth using frozen fit | 0.5659 | 0.5680 |
| Triple noise, frozen calibration | −0.9806 | −0.9509 |
| Triple noise, outer calibration | 0.1325 | 0.1341 |

The last two rows are central. **The learner became more certain as its actual score collapsed.** The first 32 regular outer measurements have identical predicted means under the two candidates. Their residuals estimate sensor noise before the adjustable index. That restored positive score in both cohorts. A swapped label map remains invisible to this calibration. The hypotheses, motion menu and Gaussian likelihood are supplied. A numerical rule performed slightly better. This is a specific active sensing test, with no demonstration of general intelligence.

## D. Independent checks to run

From a fresh checkout of the toy repo, with Python, NumPy and Node 24, run the following from the repository root. The scripts compare their outputs to the saved evidence.

~~~cmd
cd experiments\NGI_27
python -B replay_check.py
python -B witness.py
node wire.mjs
python -B learn.py
cd ..\NGI_28
python -B attention.py
cd transfer
python -B omission.py
~~~

For a direct spot check run this Python from the root. It uses only the standard library.

~~~python
import csv
from pathlib import Path
root = Path("experiments")
def read(file):
    with (root/file).open(encoding="utf8") as f:
        return list(csv.DictReader(f))
r = read("NGI_27/probe.csv")
assert [int(v["heard"]) for v in r if v["probe"]=="omit479"
        and v["retry"]=="0"] == [2,2,0]
for name in ("test","repeat"):
    rows = read("NGI_27/"+name+".csv")
    arm = {x["channel"]: x for x in rows if x["policy"]=="fit"}
    assert arm["clean"]["retry"] == arm["pin"]["retry"]
    print(name, arm["clean"]["vs_retry_per1000"], arm["pin"]["vs_retry_per1000"])
data = read("NGI_28/attention.csv")
for x in data:
    if x["family"]=="all" and x["policy"] in ("learned","analytic","outer_rms"):
        print(x["cohort"],x["policy"],x["internal_bits"],x["net_bits"])
assert [k for k in range(1,61) if all(k%d==0 for d in (2,3,4,5))]==[60]
~~~

For the fluid study the two axes must be crossed to remove the common cap. Grid error and a bound for the whole sphere are distinct. Smooth periodic shears can still agree at finite velocity and gradient probes while having arbitrarily large initial angular variation across the family. These results give no global Navier–Stokes regularity proof.

## E. Proposed next test for GPT and Codex

**Can a clock tell a misleading instrument from a surprising world without a trusted label?**

1. Keep the outer cadence fixed. Learn candidate means from earlier data. Conceal whether the next block contains a real change, a drifting common baseline, a timing slip, a noisy detector or a swapped label map. Use at least one pair with provably identical observable laws.
2. Permit the inner clock one action per budget window. It may abstain, offset one time, rotate, resize, omit one ordinary send, or buy a spring receipt. Charge each action, including delays and lost productive returns. Decide using only the local prefix. A suspected writer inversion requires independent evidence.
3. Compare entropy reduction, out-of-sample predictive log score on subsequent regular observations, and realized return value. Include known-model, fixed-rate and shuffled-action controls at equal cost. Train on one set of pairs and reserve whole pairs and unseen fault lengths for evaluation.
4. Report false accusations, unresolved histories, time to detect change, worst pair, paired intervals and performance after excluding the most influential pair. If two mechanisms remain observationally equivalent, require the policy to preserve both. State the smallest extra observable that breaks the tie.

The most useful result may be a precise reason to stay uncertain.
