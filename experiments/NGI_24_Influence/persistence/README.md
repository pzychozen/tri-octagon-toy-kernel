# NGI 24 · Should a clock trust a rhythm that worked before?

An upper gate repeats a hidden rhythm. The lower controller chooses when to shift its own gate. After a disconnected interval and a change of oscillator preparations, the same clock pattern can recur or reverse. Can a successful return teach which offset to use next time?

**Yes, for a recurring pattern. But an ordinary contact already identifies the needed gate parity.** Credit from locally verified returns improved subsequent performance over erasing the same memory. Contact credit worked better here. Retaining a stale preference caused much larger losses than the gains from a correct preference.

[Executable](learn.mjs) · [Results](summary.csv) · [Paired costs](paired.csv) · [Training](training.csv) · [Held-out trials](held.csv)

## What changes because of the memory?

Each cell counts actual upper reversals on paths returning to the lower end during scoring windows. Test cohort 55100 uses 128 fresh native seed pairs. Both upper starts and two delays give 512 trials per row. Each trial has 24 blocks. The other columns repeat the test with cohort 35100.

| Lower policy | Same 55100 | Reversed 55100 | Same 35100 | Reversed 35100 |
|---|---:|---:|---:|---:|
| Fixed | 7,693 | 7,693 | 8,119 | 8,119 |
| Change after a silent block | 22,443 | 22,443 | 24,115 | 24,115 |
| Verified return, erase preferences | 18,878 | 18,878 | 18,026 | 18,026 |
| Verified return, keep preferences | 19,771 | 13,816 | 19,760 | 13,733 |
| Contact, erase preferences | 21,394 | 21,394 | 21,120 | 21,120 |
| Contact, keep preferences | 22,417 | 11,414 | 22,244 | 11,381 |
| Contact, reconsider after two misses | 20,441 | 21,114 | 21,175 | 20,358 |

The simple silence rule won on raw effects. Retained contact preferences cost only 3,629 lower gate changes against 9,314 under silence on the first unchanged cohort. At 0.25 points per change they beat silence by 1,395.25 points but lost to it by 453 points in the second unchanged cohort. On first-cohort unchanged trials, freezing further learning after reconnection gave just 11,924 effects with retained contact preferences. Continuing to fill unknown slots mattered.

The first four blocks isolate the immediate effect of recall. Each slot occurs only once, so subsequent learning cannot change another decision in that cycle. In cohort 55100 the verified-return controller raised the first-cycle count from 667 to 741 on the same schedule and dropped it to 564 after reversal.

### What silence can and cannot teach

Within a stable block, the lower gate is open when `(t + lowerOffset) % 2 = 0`. At the upper launch time, the other gate must satisfy `(t − D + upperOffset) % 2 = 1`. A contact proves

    lowerOffset XOR upperOffset = 1 XOR (D mod 2).

The controller never sees the upper offset. This identity explains why a contact suffices. Failure to hear a contact is ambiguous. In cohort 55100 with retained contact preferences, 6,909 of 9,237 correctly aligned blocks on the unchanged schedule were silent during scoring. Toggling on every silent visit erased useful evidence. Using just four offset bits with this rule gave 20,141 effects with memory against 21,348 after reset.

### How often can the rhythm reverse before the memory hurts?

Give one point per scored effect and subtract 0.25 for each lower gate change. Relative to erasing its own preferences, the retained contact controller gained 832.75 points on unchanged schedules and lost 9,960.50 on reversed ones in cohort 55100. If the two conditions mix with reversal probability p, the average advantage crosses zero at

    p = 832.75 / (832.75 + 9960.50) ≈ 7.72%.

The same calculation gives 8.71% in cohort 35100. These are descriptive crossovers at the selected price and the two supplied conditions. Even in the first unchanged cohort, pooling starts and delays within seed, the 832.75-point gain came from 55 wins, 3 ties and 70 losses. Pricing a shift at 2 points instead produced a 499-point loss. The paired table reprices fixed actions. It includes no training or storage charge.

## Protocol

1. Use the [pilot's](../pilot/listen.mjs) 047 Exchange geometry, reach tests, signed turn law and short pin certificate. Each native seed pair uses lower seed base + i and upper seed base + 10000 + i for i = 0…127. Train separately for each pair at base 15100, each one-way delay D of 15 or 16 and each starting schedule. Test that learned state on the corresponding pair from a different base. The two test cohorts reuse trained states. Cohort 55100 informed exploratory refinements. Cohort 35100 was added afterward as a check and also occurs in earlier studies.
2. Give the upper gate a repeating external offset sequence 0011 or 1100, one digit per 128 ticks. The lower agent knows the slot period and registration. It receives neither the sequence nor a signal of schedule change. It picks offset 0 or 1 before each block and observes only its chosen action. Both gates use fresh native recordings for test. The first 48 ticks of each block allow traffic already in flight to clear. All contacts and pole changes still occur. The final 80 ticks provide the feedback and effect score. Both readings of a certificate must occur in this window. Every issued certificate is checked against the hidden upper record solely for grading.
3. For each of four slots store a proposed offset, initially zero. Without positive feedback toggle that slot for its next visit. The `contact` policy rewards at least one local contact and `proof` rewards at least one locally certified remote reversal. The `Lock` versions add four validity bits that permanently protect rewarded slots. The `Retry` versions add four more bits to remember the first missed reward on a protected slot. Two successive missed rewards on its visits clear that protection and toggle the offset. The `quiet` control uses one bit and applies the last block's contact rule to the very next block.
4. After 24 training blocks disconnect for 4,096 **external controller ticks**. The local phase counter advances by eight complete cycles while table updates are suspended. Clear all flight, reader and pole state. Start both new oscillator tapes at sample zero. Compare retained, erased, one-slot rotated and frozen tables. Test either the same upper schedule or its complement. This retention is explicit digital storage. No native oscillator evolves during the gap. Four, eight or twelve policy bits exclude the phase counter, gate state, timing calibration, destination history and simulation arrays.
5. The replay scores only paths ending at the lower observer. `allEffects` includes the warmup portions too. `net4` and `firstNet4` are integer quarter-points with movement charged from initial lower offset zero. Upper movement follows the external schedule and is common across policies. `lockedWrong` counts protected visits where parity is wrong. All retained protections were correctly aligned on unchanged schedules. The experiment addresses local timing under a common tick grid with reliable launch logs. A proven routing effect says nothing about message meaning.

## Reproduce

Run in a Conda-enabled Command Prompt from this directory. Reuse the pilot sample directory if already prepared.

```bat
conda activate torment
python -B ..\pilot\prepare24.py "%TEMP%\tri24" --reuse
node learn.mjs "%TEMP%\tri24"
```

The default compares all four tables after line-ending normalization. Add `--write` to regenerate them.
