# Two twelves and the order of a journey

A geometric supplement to Hilmir Frímann Halldórsson's [two grids](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/7d4e25458ff87e31002e8a36eb737ae5ed2b6c4c/notebook/geometry/zeros/Twelves.md) and [three-zero study](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/7d4e25458ff87e31002e8a36eb737ae5ed2b6c4c/notebook/geometry/zeros). This is a standalone review draft.

Open **Two_Families.html** offline. Compare paths I and III. Both finish at the starting observer. The first retraces its path and the third makes one full observer turn. Path II ends at the opposite observer. These are constructed walks between sectors.

## 1. Erase the side names

Let A, B, C denote the squared side lengths. Retain one letter for every transverse crossing and ignore which side was marked.

- **E** records two equal sides, such as B = C.
- **M** records a squared side equal to the mean of the other two, such as 2A = B + C.

Use a continuous closed path in the side-contrast plane with finitely many transverse events. Keep labels fixed in forming the geometry. Start off the six lines and avoid their common zero. Measure winding w of the contrast, whose angle equals twice the relative bearing angle up to a constant. This is the chart used in the linked study. The observer is exchanged precisely when w is odd.

**Result.** Repeatedly delete adjacent EE or MM from the ordered word until neither remains. Call the remainder R. Then

$$ |R|=12|w|. $$

Thus one retains the magnitude of the winding even after removing all A/B/C labels, event coordinates, directions and times. A choice of initial sector parity would also fix the sign. Reversing the initial convention changes the sign. The two letters alone cannot distinguish those mirror choices.

**Argument.** In the contrast plane the families alternate every 30 degrees. Lift the sectors between successive rays to consecutive integers. At any sector the two bounding rays are of opposite types. Crossing the same type again immediately therefore goes back through the same boundary. Removing both steps leaves the sector unchanged. The remaining alternating sequence can only move in one direction. Its length equals the absolute net displacement, which is 12 times the magnitude of the winding. The result holds for every order of cancellation. The 15 degrees between observer marks arise by halving the contrast angle.

## 2. A three-way comparison

Write F = MEMEME and H = EMEMEM. Starting in sector zero, these move six sectors forward or backward when read at a block boundary. Each block uses every line once.

| Path | Blocks | E / M | Reduced length | Net contrast turns | Observer |
|---|---|---|---:|---:|---|
| I | FFHH | 12 / 12 | 0 | 0 | Returns |
| II | FFFH | 12 / 12 | 12 | 1 | Exchanges |
| III | FFFF | 12 / 12 | 24 | 2 | Returns |

The number of visits to each of the six individual lines is four in every case. With this constraint, fixing the starting sector and counting each ordered letter sequence separately gives exactly 11,662 walks. The counts at winding −2, −1, 0, 1, 2 are 1, 1,456, 8,748, 1,456, 1 respectively. Every line has an even count, so all six linear-test signs return to their starting values. They identify the original sector modulo 12. These are finite combinatorial counts. No sampling distribution on physical paths is implied.

The script checks this in two ways. It recursively counts paths by current sector and remaining line quotas. It also enumerates every word and checks the cancellation rule and state updates. The permitted steps are exactly the two choices across the current bounding rays. No words are merged by rotation or reversal.

## 3. Four states or five

For the exchange bit at arbitrary winding use the existing two-bit algorithm, now feeding the two whole families. Start at (0,0), toggle the first bit on M, and toggle the second bit on E if the first bit is 1. At closure the second bit equals the exchange flag. Each repeated identical pair cancels in the algorithm. Six successive ME pairs give one full contrast turn and flip the output at a block boundary. EM works as well.

There is a second proof of this parity result. Counting ordered M-before-E pairs sums nine different two-line parities from the original study. Each equals the exchange bit, and nine is odd. More generally merging the six lines into two disjoint classes of sizes p and 6−p gives the exchange bit by this pair-count rule exactly when p is odd, as a rule for all loops. For even p this particular sum is always even.

**Five-state theorem.** Suppose it is known in advance that $|w|≤2$. A deterministic single-pass machine with a fixed start, only M and E as inputs and final-state output needs exactly five states to report $|w|$ on the full promised domain. Start at zero. Work modulo five.

| Input | New state |
|---|---|
| M | −s |
| E | 1−s |

Output the smaller of s and 5−s. Each letter acts by a reflection, and ME adds one. On an alternating remainder with 12w steps in the positive convention the state advances by 6w, equivalent to w modulo five. It subtracts for the other convention. The output decodes all five possible signed windings into three magnitudes.

For necessity let T be the transition induced by ME, and let s be the start. The empty word, (ME)⁶ and (ME)¹² require three different outputs. A repetition among s, Ts, …, T⁴s with gap 1, 2 or 3 would force T⁶s = T¹²s. Gap 4 would force s = T¹²s. Hence the first five states must be distinct. This lower bound permits variable word lengths. It makes no minimum claim for a test restricted to 24 letters.

**Limit.** Three turns and two turns give the same five-state magnitude. In particular the published 3B schedules below demonstrate why the promised bound matters. The parity algorithm and the full cancellation rule work for arbitrarily large winding.

| 3B spread | Events | After cancellation | Absolute winding |
|---|---:|---:|---:|
| 0% | 36 | 36 | 3 |
| 3.6% | 38 | 36 | 3 |
| 3.6608% | 40 | 36 | 3 |
| 3.6609% | 40 | 24 | 2 |
| 3.7% | 40 | 24 | 2 |

## 4. What this leaves open about arithmetic

The published [rank and span proof](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/7d4e25458ff87e31002e8a36eb737ae5ed2b6c4c/notebook/geometry/zeros/Span.md) identifies the special step 8. I tested one possible intrinsic assignment to the two families. For an admissible squared height P, split by the parity of (P−1)/8. This is the parity of the sum of the two progression indices, since the remaining term is a multiple of eight. It is well-defined even at the shared height. It splits the 24 distinct levels into 13 even and 11 odd. This rules out that assignment. The arithmetic bands through 25 and above 25 each contain twelve. No canonical map from heights to individual directions is assumed.

## 5. Audit

Run from the extracted directory using Python 3.10 or later and stock Lean 4.37.0-rc2 with Std.

~~~sh
python -B check.py
lean -DautoImplicit=false -DwarningAsError=true TwoFamilies.lean
~~~

Pass the local path to the pinned notebook/geometry/zeros folder as the optional first argument to check.py to replay the two original CSVs. The included check.log records that run. The tables are sorted by stage and dyadic event time when required. A missing group for 3B chord represents the original zero-event case. The 194 earlier event rows and five schedules are inputs. No interval isolation is rerun here.

TwoFamilies.lean checks 17 discrete statements including cancellation, the alternating remainder length, reflection of the starting convention, the two-bit algorithm, the five-state construction, its five distinct necessary states and the three-turn counterexample. The continuous geometric reduction is the argument in section 1. The finite enumeration and arithmetic split are Python checks. The supplied logs identify the scope of each verification.
