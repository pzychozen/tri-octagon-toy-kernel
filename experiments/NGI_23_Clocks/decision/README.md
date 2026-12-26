# NGI 23 · Which packet deserves a closer look?

Give the lower observer one detailed read per three contacts. At each contact it must decide **before seeing that packet** whether to read its signed areas. Can it correctly address more replies to the original upper gap?

The decision allocates real observations in a replay. A reply is a proposed address, graded against the earlier departure. There is no simulated delivery or effect on the sender. This tests the value of buying a measurement before a deadline. It does not predict a future departure or identify a sender.

## Results at a two-tick deadline

Each column counts correct addresses over the same heard contacts. All policies declined unresolved addresses. There were zero wrong addresses under the simulated measurement and registration assumptions.

| Test | Contacts | Best fixed slot | Clock phase alone | Phase and pins | Read every packet |
|---|---:|---:|---:|---:|---:|
| Fresh | 67,136 | 50,603 | 54,776 | 57,169 | 62,677 |
| Fresh, 10% loss | 60,540 | 27,823 | 35,278 | 38,056 | 48,453 |
| Split | 30,909 | 20,872 | 23,144 | 23,671 | 27,267 |
| Split, 10% loss | 27,852 | 10,845 | 14,000 | 15,400 | 20,285 |

The best fixed slot is the highest of three fixed controls per row, chosen after grading to give the controls an advantage. On clean split data, phase and pins used 10,305 reads against 10,298 for phase alone. The extra 527 answers were unevenly distributed. Phase and pins won on 32 preparations, lost on 16 and tied on 80, counting preparations without contacts. With 10% loss, it used 9,287 reads against 9,285 and gained 1,400 answers.

**Much of the advantage came from timing alone.** The training proxy succeeded on 9,553 of 11,139 contacts at tick 6 modulo 12, but on zero of 9,498 at tick 4. Reading the first ambiguous packet in each triple reproduced the first-slot control. Pins alone always left the immediate address ambiguous here.

## Design and limitations

- Train once on lower seeds 15100–15227 with 10% hidden loss, 62,767 contacts. Hold out 35100–35227. The split condition pairs these same lower seeds with upper seeds 45100–45227. The groups share timing and registration. The two tests reuse seeds.
- Use the [pilot observer](../pilot/gaps.mjs) with hidden turns allowed on silence. Basic observations are the lower pin letters, pole change and local clock. Lower calibration is free. Spending a read permits the packet cone test before discard, even for rejected messages. A selected measurement can also help nearby addresses.
- Fit a table from the training stream using a proxy. Count when the current packet's cone alone gives one departure while pins alone still leave ambiguity after 14 ticks. This uses delayed lower observations in training only. No upper truth enters training or selection. Smooth each frequency with eight observations at the global rate. Keys in [fit.csv](fit.csv) are tick modulo 12, arriving letter, turn, prior contact two ticks ago, nearest pin 30 ticks ago (3 if absent), and immediate pin ambiguity. Single-number keys give the phase-only control, added after the first comparison.
- In each triple, take the first read if its score reaches the training average of max(score, mean score), the second if it reaches mean score, otherwise the third. These are heuristic stopping thresholds. The phase-only control uses its own table and thresholds. Each fixed control buys the same slot in every triple. A final incomplete triple can change expenditures by one per preparation. No policy sees the end of the stream in advance.
- Grade the same arrivals at t, t + 2 and t + 14. Leave the final 14 ticks for pin observations only. The script checks prefix agreement at three cuts on one seed per condition. The grade is for addressing only. Treating the whole packet comparison as one charged operation and calibration as free is a design choice.
- [Summary](summary.csv) reports an illustrative score in hundredths. Correct earns 100, wrong loses 100, declining earns zero. Each detailed read costs 10 and each tick of delay costs 1 per address, including declines. With these prices, buying every read at +2 beat the restricted policies in all four tests. At +14 the fitted listener on clean split data got 26,607 addresses but paid enough delay to score below its +2 result. These scores are sensitive to the chosen prices. [Per-seed rows](runs.csv) allow repricing.

## Reproduce

From this directory in a Conda-enabled Command Prompt, use the same samples as the pilot. The default run verifies all three CSV files byte for byte after line-ending normalization. Add `--write` to the Node command to regenerate them.

```bat
conda activate torment
python -B ..\pilot\prepare23.py "%TEMP%\tri23" --reuse
node action.mjs "%TEMP%\tri23"
```
