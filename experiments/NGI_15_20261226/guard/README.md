# NGI 15 • Can the four symbols coexist with protected memory?

**Yes, on the tested synchronized receiver.** The two lessons and the three-state prediction tendency survive every tested independent phase turn. The previous observation uses a comparison across the two groups. Independent group turns preserved that observation in only 1,751 of 5,404 visits, even though all older controller decisions and the final protected undo still passed.

This is an isolated simulation. The seven receiver triads evolve with the explicit accumulators disabled. Teaching, panel reads, counter access and group turns are experimental operations. Nothing here changes the native dynamics.

## Live enrollment

[prepare.mjs](prepare.mjs) rebuilds the [NGI 14 guard](../../NGI_14_20261226/guard/README.md) on the same 192 sampled preparations from 414 previously feasible layouts. It re-enrolls the four protected responses, installs the two adviser registers and the inspector or provisional voting register, then runs the original guarded edit. Face 6 has one of these two jobs in each layout.

The [NGI 14 receiver](../../NGI_14_20261226/relay/receiver.mjs) receives two successive lessons on the occupied faces. Each uses its own six-window orientation burst of 960 updates and spring teaching burst of 360 updates. Counts alone drive decoding. The grader checks the decoded minimum against the intended route. There are 192 learned teacher rows from NGI 13. Each serves once in each position. The pairing holds the favorite fixed and reverses the rare route. The smallest winning count gap was **15 updates**, above the 14-update rejection threshold.

| Symbol | Read operation | Write operation |
| --- | --- | --- |
| First avoided route A | (c₆ − c₃) mod 3 | Shift c₆ |
| Second avoided route B | (c₂ − c₃) mod 3 | Shift c₂ |
| Last observation V | Nearest panel to arg(S₃ conjugate(S₁)) | Turn faces 2, 3 and 6 together by 0 or ±120° |
| Tendency m | ((c₄ − c₁) mod 3) − 1 | Shift c₄ |

A counter shift adds 0, 4 or 8 modulo 12. This preserves the residue modulo four, hence the periodic drive in exact arithmetic. These labels require direct counter access and synchronized updates. A common rotation cancels out of the vote. Five local gaps alone do not determine it.

[bank.json](bank.json) contains the live seven-face states from the inspector layout after initializing V = 2 and m = 0, applying a random common turn and waiting 4,096 updates without either teacher. All six distinct ordered route pairs occur 32 times. The bank's h, a, b and fav are grading metadata. The receiver reads the faces f. [teaching.csv](teaching.csv) records both headers, route counts, smaller count lead, shifts and guard errors. Verification uses a copy for undo, leaving the delivered starting state intact.

## Directed replacement test

[matrix.mjs](matrix.mjs) repeats the live enrollment in both layouts. After checking the actual pair and its original undo on a copy, it imposes test words. For every ordered transition i → j among the 81 base-three codes (A, B, V, m + 1), the fixture index is (81i + j) mod 192. This covers every transition once per layout across the 192 preparations. These are synthetic memory checks. Equal lessons are included. They do not represent 81 learned contexts or independent data sets.

Each source and target is read immediately and after its own 4,096-update hold. Every transition also passes the 325-tick radio undo and another 4,096-update hold while keeping the latest word. Strict undo recovers the four original response signs, two original primary gains, interval boundaries, width payload, local angular registers and identity map within 10⁻⁹. Before undo the grader also requires the four edited signs to survive ±5° perturbations. Inspector categories, adviser counts, provisional stages and voting slots are checked for their respective layouts.

| Measurement | Inspector | Voting |
| --- | ---: | ---: |
| Directed transitions and strict undo passed | 6,561 | 6,561 |
| Nonzero c₄ shifts | 4,374 | 4,374 |
| Nonzero outer turns | 4,374 | 4,374 |
| Changed absolute face 3 chart | 4,374 | 4,374 |
| Changed signed product J₃ by more than 10⁻¹⁰ | 4,374 | 4,374 |
| Minimum protected margin | 5.011° | 5.011° |
| Smallest observed vote sector clearance | 0.411° | 0.411° |

The older absolute phase check cannot be assumed to survive. The small vote clearance also rules out treating the old five-degree guard as protection for the new trit. [Summary](matrix.json) · [Transition records](matrix.csv.gz)

## Active controller replay

[legacy.mjs](legacy.mjs) replays the original NGI 11 ongoing inspector tapes and NGI 10 provisional voting tapes. It cycles prescribed four-trit words while the older controller still processes its actual requests. It checks the old choices before revealing outcomes and verifies returned words, calibration or voting slots, score and count, protected responses and final undo. [voting.mjs](voting.mjs) exposes the three private face references of the voting controller. The test checks its source against the original with exactly that change and a relative import adjustment.

| Archive | Visits per arm | All three counter symbols correct in each arm | V correct after common turns | V correct after independent turns |
| --- | ---: | ---: | ---: | ---: |
| Inspector, 24 histories | 4,608 | 4,608 | 4,608 | 1,492 |
| Voting, 8 histories | 796 | 796 | 796 | 259 |

The two arms reuse the same histories. Each visit includes 4,096 free updates. The independent arm uses the archived disturbance schedule. The common arm applies its first angle to both groups. All legacy checks passed. [Summary](legacy.json) · [Visit records](legacy.csv.gz)

## Optional check and its limit

[witness.mjs](witness.mjs) spends one additional counter relationship to check all four symbols. The bank and prediction policies do not use this option. With all arithmetic modulo three, write P = c₅ − c₁ = A + B + V − m. The residual is

    P − A − B − V + m = c₅ − c₆ − c₂ + 2c₃ + c₄ − 2c₁ − V − 1.

The minus sign on m in the write keeps both shared references visible. Every used counter and the vote has a nonzero coefficient. Any one changed trit therefore raises an alarm. This check cannot locate the error.

One word per live inspector preparation cycles through all 81 words. Each receives a 4,096-update hold and strict undo. Faults are then injected on copies. Each counter fault adds ±4 modulo 12 and each vote fault turns the outer group by ±120°. This isolates symbol damage from a changed drive.

* All 2,688 single faults were detected, including edits to either shared reference.
* Of 16,128 two-location faults, 8,064 formed another acceptable word.
* If only V is damaged, recovering it from the other symbols works in 384/384 cases. With the same repair applied after damage only to P, all 384 repairs produce a wrong but accepted vote.

**An alarm alone does not justify overwriting a vote.** [Per-preparation records](witness.csv) include the unassigned old chart check and the unassigned new residual as controls. Neither is independent redundancy until a coordinate is reserved and written.

## Reproduction

Use Node 24 from this directory with the sibling NGI studies and Lab present. The following commands recompute and compare the evidence. Comparison of compressed CSV files uses the decompressed text. The scripts write evidence only when the environment variable GUARD15_WRITE equals 1.

```text
node bank.mjs
node matrix.mjs
node legacy.mjs
node witness.mjs
```
