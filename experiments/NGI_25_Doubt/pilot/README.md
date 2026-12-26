# NGI 25 pilot replay

A local contact can rule out a strictly reply-only history under a shared opening schedule and a fixed round trip. That conclusion alone did not predict the value of one more retry.

**Replication.** The supplied decision script and an import-safe version ran in separate directories on the same 1,536 prepared trajectories. All eleven CSV files matched byte for byte. The audit checked the cost identity and return bounds on 218,112 episode rows and replayed the selected interventions. This checks repeatability with the same inputs and forecast implementation. The observer, policy and grading remain outside the native kernel.

## Three pilot cases and a fresh counterexample

[The viewer trace](witness.json) gives the contacts that narrowed the feasible delay set and the ensuing forks. The pilot examples use odd lower opportunities and mode 0. The last case uses even opportunities and mode 1. All use the independent upper calendar on a common tick grid. The stored three-bit mask starts with delays 18, 19 and 20. At a contact t, remove each delay d for which the lower opening at t − 2d was impossible. For each illustration the first narrowing leaves 18 and 20. Only 19 fits the later observation, so the intersection becomes empty. Other contacts can intervene.

| Lower seed | Delay | Decisive contacts | Retry → upper → return | Stop / retry letter | Productive returns, stop / retry |
| --- | ---: | --- | --- | --- | ---: |
| 115100 | 20 | A at 463 and 757 | 783 → 803 → 823 | C / A | 30 / 100 |
| 135157 | 18 | C at 63 and 829 | 859 → 877 → 895 | A / C | 33 / 104 |
| 135157 | 20 | A at 139 and 833 | 861 → 881 → 901 | C / A | 29 / 34 |
| 175132 | 19 | A at 198 and 220 | 366 → 385 → 404 | C / A | 62 / 13 |

Each upper seed is the lower seed plus 10,000. All four retries hit upper B while live and reversed its pole. Both branches heard a contact at the decisive return. The 5,000-tick totals include subsequent changes in behavior. For 115100, restoring the single launch at 783 produced the same actions as the spare-retry rule. Each of five other single restorations left the count at 30. In 175132 the same A–A pattern, negative-to-positive upper reversal and C-to-A return accompanied a loss of 49 productive returns.

The trace codes pins as 0, 1 and 2 for A, B and C. Null means absent. Its upper pin and pole fields are grader information restricted to the scheduled return path. The actor only uses its local contact and opening history. Replaying an unrelated lower schedule, permitting delayed replies or changing the lag can invalidate the exclusion test.

## Checks and limits

- The 24-tick recency rule earned 68,351.48 points against 59,900.47 for adaptive paid probes in the first held-out cohort. Direct scalar probabilities gave identical choices to the labelled pin projection.
- With reply-only partners included in the next cohort, the selected 48-tick minimum restart spacing earned 118,267.94 against 116,488.54 for recency alone.
- Among 3,072 reply-only histories in the stopping test, exact eligibility and the three-delay mask each made zero false exclusions. Checking actual withholding produced 1,309. Underestimating the known delay by one tick produced 767.
- In the last 6,144 histories, allowing one spare retry with known delay improved productive counts in 17, reduced them in 13 and tied in 6,114. The score gain of 68.98 became **−6.72** when pair 135157 / 145157 was removed. With uncertain delay the gain of 8.04 became **−67.78**. All pairs remain in the main results. These histories reuse 128 distinct seed pairs.

**Exploratory recurrence check.** Of the last 3,072 ordinary histories, 842 excluded all three delays. The sequence of fits {18,20} then {19} accounted for 276. The two narrowing observations used the same pin in 118. In that subgroup, the spare retry actually occurred in 58 histories, improving productive counts in five and reducing them in two. Excluding 135157 left 55 attempts, three gains and two losses. This subgroup was chosen after inspecting the examples and supplies no independent test of a prediction rule.

## Frozen comparison on 128 new pairs

[The fresh test](fresh.mjs) kept the 18–20 mask, restart spacing, prices and subgroup definitions fixed. It used seeds 175100–175227 paired with 185100–185227, two parities, two calendars, two starting modes and the three delays. The 6,144 [matched histories](fresh.csv) include ordinary and reply-only partners. These are repeated conditions per pair. All 3,072 reply-only histories retained the possible delay and had identical actions under both policies.

| Ordinary histories | Histories | Extra retries used | Productive count improved / fell | Change in returns | Change in points |
| --- | ---: | ---: | ---: | ---: | ---: |
| Paired upper calendar | 1,536 | 313 | 2 / 1 | +7 | −2.78 |
| Independent upper calendar | 1,536 | 368 | 8 / 7 | −108 | −119.14 |
| Both calendars | 3,072 | 681 | 10 / 8 | −101 | −121.92 |
| Same pin, {18,20} then {19} | 109 | 62 | 2 / 5 | −140 | −141.85 |
| Different pins, same exclusions | 167 | 76 | 4 / 1 | +21 | +18.71 |

The last two rows are subsets. All 138 executed retries within this pattern occurred on the independent calendar. The same-pin subgroup reversed from +82.23 points in the exploratory test to −141.85. Removing its largest negative pair, 175210 / 185210, still leaves −56.83. The different-pin result relies on four improvements, with 14.93 points from one pair.

Across all pairs the spare retry lowered the productive count from 125,500 to 125,399. Eight pairs gained points, 111 lost and nine tied. Leaving out the most negative or positive pair gives −36.84 and −136.49 respectively. The three-delay stop policy scored 109,354.30, the spare retry 109,232.38, continued 48-tick retries 109,086.99 and recency alone 107,546.39. On ordinary partners alone recency scored highest among these four. The two repeated pin letters did not generalize as a reason to spend the retry.

## Reproduction

From this folder in a Conda-enabled Command Prompt with Node 24.24, generate the local forecast helper and the binary samples, then send the eleven outputs to a new directory. Use `--reuse` on the Python command only with trusted matching inputs.

```bat
conda activate torment
set "PILOT=%CD%"
set "REPLAY=%TEMP%\ngi25-%RANDOM%-%RANDOM%"
python -B setup25.py "%REPLAY%\samples"
python -B -c "from setup25 import sys, Path, save; [save(Path(sys.argv[1]), s+i) for s in (175100,185100) for i in range(128)]" "%REPLAY%\samples"
cd /d "%REPLAY%"
node "%PILOT%\decide.mjs" samples
node "%PILOT%\audit.mjs" samples
node "%PILOT%\recurrence.mjs" samples
node "%PILOT%\fresh.mjs" samples
```

[The audit](audit.mjs) reads the saved tables beside the script. Pass `--write` to regenerate the trace there. [The recurrence check](recurrence.mjs) independently replays the final ordinary histories using the frozen policies. The fresh test checks its separate CSV and accepts `--write` to regenerate it. Importing [decide.mjs](decide.mjs) performs no training or output. Call `train(folder)` before using forecast-based policies. The training set contains 34,036 randomized NGI 24 observations.

Start with [probe totals](totals.csv), [restart totals](restart-totals.csv), [stop totals](stop-totals.csv) and [retry rows](retry.csv). The other outputs are [probe calibration](fit.csv), [probe histories](episodes.csv), [alarms](alarm.csv), [restart calibration](restart-fit.csv), [restart histories](restart.csv), [stop calibration](stop-fit.csv) and [stop histories](stops.csv). Each productive return earns one point, each launch costs 0.01 and a trial or restart costs an additional 0.02. `net100` is in hundredths. In restart totals reply 2 pools the two fixed conventions. In stop totals reply 2 switches convention and reply 3 pools the fixed conventions.
