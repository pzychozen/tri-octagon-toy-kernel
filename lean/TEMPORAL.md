# When the last pair comes back with the wrong sign

## Result of the Lean follow-up

For the paper’s **12-bit, one-eighth-period** event rule, the least number of pairs guaranteeing a reversed last-label sign for *every* incoming harmonic grid state and *every* sequence of that length or longer is **64**.

The [paper](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/COMPACT_TEMPORAL_ENCODINGS/publication/v0.1/failures.tex#L46) proves 67 sufficient and explicitly leaves minimality open. [Saturation.lean](TriOctagon/Saturation.lean) checks that result first (`after_67`, `reversal`). The later `exact_threshold` theorem is a new deduction about the same map. The source manuscript is unchanged.

The threshold is for the specified directional readout. A reversed sign still distinguishes the two labels here. In particular this result alone cannot show that the last label was erased.

## From real pulses to two integer maps

[CellBounds.lean](TriOctagon/CellBounds.lean) bounds the pulse factor $B_1=(\sin(\pi/32)/(\pi/32))^2$ and proves the rounded increments $a=167$, $b=193$, $e_0=18$, $f_0=255$. Every cell is strict, including after negation and integer translation. The step is $1/1024$. Each real and imaginary code is clipped to $[-2048,2047]$ after **each event**.

For a single complex block $(r,i)$, the two updates use these consecutive increments.

| Map | First event | Second event |
|---|---|---|
| A | $(167,-193)$ | $(255,18)$ |
| B | $(167,193)$ | $(-18,-255)$ |

LQ applies A to the plus block and B to the minus block. UQ exchanges them. The mean is absent from the directional calculation. `exact_blocks` connects rounding the real increments to the clipped integer updates, and `paired` simplifies both compositions.

## Why three pairs can be removed from the sufficient bound

The real codes are at least 2029 after 28 pairs. The additional information is in the **upper cap of the imaginary update**. Map A decreases the imaginary coordinate by 175 down to a floor of −2030. Map B decreases it by 62 with a ceiling of 1792 and floor of −2048. From the largest input, either map therefore gives at most 1872 after one pair and 1792 after two. Hence at $n\ge2$,

$$
i_n\le\max(-2030,\,1792-62(n-2)).
$$

At 63 pairs that upper bound is −1990. From anywhere in the resulting rectangle the next A produces $(2047,-2030)$ and the next B produces $(2029,-2048)$. The same holds thereafter. The signed difference of squared magnitudes is $-36/1024^2=-9/262144$. The denominator is positive. These signatures always give the opposite sign to the last label.

## A witness that 63 cannot suffice

Start at $((0,0),(0,2047))$. Send one UQ followed by 62 LQ pairs. The exact terminal state is $((2047,-2030),(2029,-1990))$. Its signed numerator is **positive**, $234168/1024^2$. `witness_63` evaluates this history using ordinary Lean kernel reduction. `correct_63` verifies the sign. Together with `after_64` this gives the sharp all-input threshold. A fixed initial condition, different clipping interval, different lag or different observable would require a separate analysis.

## A different limit on the lossless aggregate

[Moments.lean](TriOctagon/Moments.lean) treats the [quarter-period experiment](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/COMPACT_TEMPORAL_ENCODINGS/publication/v0.1/equivalence.tex#L5) in exact arithmetic. Starting from the completed pulse formula and the paper's contact coefficients, `five_real` gives an invertible real coordinate change between the two port moments with mean and the directional representation with mean. The two histories LQ then UQ and UQ then LQ at starts 0 and 4 give the same five coordinates and the same completion time $21/4$. No deterministic decoder of those data can recover both last labels. This collision and the finite-grid reversal concern different measurement rules.

Run `lake build TriOctagon.Moments TriOctagon.Saturation` from the Lean directory.
