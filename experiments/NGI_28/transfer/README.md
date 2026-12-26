# What a withheld launch can reveal

**An observer using a single local trace could rule out a particular replay on 66 of 3,083 opportunities.** It could skip 2,782 of these tests in advance and keep all 66 detections. This result assumes a known starting pole, exact flight delay and a synchronized recording of the ordinary policy. Unrestricted playback could copy the withheld trace itself and defeat the test.

[Episode records](episodes.csv) · [Grouped counts](summary.csv) · [Simulator and tests](omission.py)

## The challenge

The [NGI 27 witness](../../NGI_27/witness.py) singled out an ordinary launch at tick 479. Here the lower clock chooses a test time using its local history. It schedules the launch as usual and suppresses it at the transmitter. A lack of sound by itself says nothing.

1. The live partner always follows the Exchange rule. It hears no launch in that slot, so its pole stays unchanged. It can still emit a letter.
2. The replay partner follows a recording made under identical preparation, clock, gate, and lower policy with the launch left intact. The lower clock has no access to this recording. The law of the ordinary policy and the candidate delay are known.

The two alternatives have exactly the same lower history until the disputed response at tick $t+2D$. No later response can arrive earlier because every flight takes $D$ ticks. We branch at the one upper slot and stop at the first possible difference. This permits exact paired scoring without exposing the alternate trace to the observer. We assume one of the two models throughout the episode, with no hidden switches.

## The missing letter

Write A, B, C as 0, 1, 2 and use arithmetic modulo three. If a planned launch aims at $g$, an open upper pin $u$ with pole $q$ reverses exactly when $u=g$. The pin emits its index minus the **updated** pole. If $u=g$, an ordinary transmission therefore gives $g+q$. Otherwise the letter is $u-q$, which cannot equal $g-q$ either. A closed pin gives silence.

Withholding removes the reversal. Hearing **$g-q$** at the due tick rules out the matched ordinary recording and implies that the live pin was $g$. In this case the omitted signal would have reversed the pole. It does not establish a productive return, receipt of message contents or a net benefit from acting.

For example, on lower seed 427102 with the paired calendar, odd ticks and $D=20$, the suppressed aim at 387 is B. The inferred incoming pole is positive. At 427 the live branch hears A. The ordinary recording gives C. The observer can rule it out by hearing A alone.

The reader starts with sign set $\{+1\}$. For each earlier launch opportunity it tries all three upper pins and a closed gate for each possible sign. It retains the updated signs that could have produced the locally heard letter, using the actual lower reach mask. This deliberately ignores correlations in the unknown upper tape. Once both signs survive, each reachable letter or silence leaves both signs possible. For a letter equal to the aim, either sign can persist without a flip. For either other letter one initial sign can yield the letter both with and without a flip. A closed gate can explain silence. Without a send, either sign can persist for any reachable letter. These finite cases are tested exhaustively.

This gives a causal cost control. At $t$, check whether both signs already survive the letters heard by then. If so, let the launch through and spend no probe. An ambiguous set cannot shrink under this reader. If the sign is still unique, it can become ambiguous while the test is in flight. The observer continues incorporating earlier replies until just before $t+2D$. It abstains whenever the letter fails to rule out replay. An unregistered initial sign makes all tests inconclusive.

## Transfer results

We reused NGI 27's two fresh cohorts. They are independent of the selected 275193 witness, but have already appeared in NGI 27. Each pair has 12 settings across delays 18–20, both parities, and paired or free upper calendars at salt zero. The normal lower policy declines the discretionary retry and retains the usual paid opportunities. The **first** experiment suppresses its first scheduled launch. The **later** experiment independently suppresses the first ordinary launch from tick 300 onward, with a contact in the preceding 24 ticks including the present tick. Require time for the +2 tick misalignment control. Each cohort has 3,072 settings per experiment. Eligible counts exclude settings with no qualifying launch. Neither settings within a pair nor the two experiments are independent samples.

| Cohort | Test | Eligible | Would reverse | Changed local reading | Tests after prefilter | Live certificates | False labels on replay |
|---|---|---:|---:|---:|---:|---:|---:|
| 427100–427355 | First | 3,060 | 121 | 106 | 3,060 | 3 | 0 |
| 447100–447355 | First | 3,048 | 145 | 115 | 3,048 | 5 | 0 |
| 427100–427355 | Later | 1,542 | 220 | 203 | 137 | 37 | 0 |
| 447100–447355 | Later | 1,541 | 194 | 172 | 164 | 29 | 0 |

The later test found 66 certificates on 57 distinct pairs. It kept all 66 when only 301 launches were withheld. Of those 301, 235 still had a unique candidate pole at the due tick. Giving the observer the true prior pole on every eligible episode instead would raise 66 to 251. This privileged control measures the cost of uncertainty. Reversing a unique sign at readout caused 23 false replay labels on the later test. Reading two ticks late caused 36 false labels on the first test. The prefilter saves interventions, with no claim that avoided launches or certificates would raise the full episode score.

## Reproduce

From this directory in a Conda-enabled Command Prompt, run the following. No downloads or fresh native solver runs are required. The program uses only Python's standard library and the [NGI 27 input tapes](../../NGI_27/pilot).

~~~cmd
conda activate torment
python -B omission.py
~~~

Use `--write` to regenerate both CSVs. The script checks all sign transitions and runs the chronological reader independently on each local prefix, once per alternative. The reader receives only lower eligibility and reach, heard letters, parity, delay and chosen test time. It never compares two histories.

In the CSV, −1 in a heard column means silence. `probe_now` is the prefilter at the decision. `known` and `inferred_sign` describe the sign just before the disputed letter, using 0 for ambiguity. `would_flip`, `changed` and `oracle` require grader access. `live` and `false_live` are certificates on live and replay prefixes respectively. `wrong_sign` and `wrong_lag` stress the **final** decoding step on replay. Each summary's all-calendar row already includes both component rows.
