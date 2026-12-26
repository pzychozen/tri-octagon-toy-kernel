# NGI 14 · Equations, evidence and replay

[Overview](README.md) · [Viewer](Nine.html) · [Code for the seven faces](cells.mjs) · [Observer audit](guard/README.md)

## What is native to which model?

The experiments import the historical [Research 042 oscillator and drive](../../notebook/TriOcta_Lab/web/portal-math.js), the [free dynamics](../../notebook/TriOcta_Lab/web/portal-gate-math.js), the three NGI 12 candidate windows from the Research 043 geometry, and the [NGI 13 teaching bank](../NGI_13_20261226/teachers.csv). Neither the primary TORMENT dynamics nor the Lab's original observers have been extended in place. The branch writes, nearest-sector read, cross-group comparison, checksum, and choice of which register to consult are experimental rules. The guard, live teaching and traffic studies have separate methods and data below.

## Why two ternary coordinates can be independent

Define the two phase groups \(U=\{0,1,4,5\}\) and \(V=\{2,3,6\}\). The five protected measurements use the edges \(01,23,41,51,63\). Adding turns \(\delta_i\) changes an edge difference by \(\delta_i-\delta_j\). Each group is connected and there is no edge between the two. The exact stabilizer of all five defined angular differences among individual phase turns therefore consists of one common turn in each group.

With \(S_i=\sum_{j=0}^2 z_{ij}\), set \(Q(S)=\arg\max_{j\in\{0,1,2\}}\operatorname{Re}(S\,e^{-2\pi i j/3})\). Require a nonzero sum and a unique winner. To write A, turn all three faces in V through \((A-Q(S_3))2\pi/3\). The residual within the sector survives. Within that sector, angles arbitrarily close to a boundary are possible. Centering the bearing would discard the residual. A second absolute sector can be put on U by acting on face 1 and its entire component. A shared arbitrary rotation makes the two absolute sectors unreliable. Observing \(Q(S_3\overline{S_1})\) instead eliminates this global angle at the cost of an extra read across groups. Only one relative angular coordinate remains from these two bearings under arbitrary common rotation. [Two live lessons](relay/dual.mjs)

The historical free update is equivariant under common rotation of a regular triad. Its radial terms depend on magnitudes. The complex sum and the unit direction of the circular mean turn together. A vanishing oscillator or an undefined mean requires separate treatment. Equivariance alone never guarantees a fixed absolute sector over time. This study uses settled preparations and checks their readback. The signed product \(J=\operatorname{Im}(z_0\bar z_1 z_2)\) changes to \(\operatorname{Im}(e^{i\delta}z_0\bar z_1 z_2)\). Mode Z suppresses its feedback into the drive. Modes H and I retain a dependence on it.

For each counter the transformation \(c\mapsto c+4\pmod {12}\) adds \(2\pi\) to the cosine argument. The drive cannot distinguish the three representatives of any mod-four residue in exact arithmetic. It is the counter value, accessed separately, that carries the symbol. Define \(B_i=(c_i-c_3)\bmod3\). A write

\[
 c_i\leftarrow [c_i+4((b-B_i)\bmod3)]\bmod12
\]

changes \(B_i\) to \(b\) because \(4\equiv1\pmod3\). Increments shared by \(c_i\) and \(c_3\) cancel. Wraparound by 12 also vanishes modulo three. The face turn does not touch this counter difference. The counter write does not touch any oscillator phase. Their two order-three actions commute, and with valid angle sums and a fixed chart the reader separates all \(3^2\) outcomes. Replacing the turn with a second counter write on a different face gives the two-counter construction. The two differences share one reference, so independent writability is compatible with correlated failures.

## Full capacity versus fault detection

With two symbols and every possible pair in use, a substitution can turn a word into another valid word. Duplicating one symbol permits an agreement test but leaves only three valid words. A third **coordinate**, using the outer sector on the same seven faces, can protect all nine pairs. Write the two counter differences A and B and set the outer-sector reading to \(A+B\bmod3\). Refuse when it fails.

A one-step change to either difference or the phase label fails that test. A one-counter slip on the reference changes both A and B by the same nonzero amount. Twice this amount remains nonzero modulo three. Conversely, an outer turn of +120° together with a +4 shift on counter 2 changes the stored sum and B by the same unit. This is a valid but wrong word. The check provides no general correction. It consumes a third degree of freedom and restores the phase-reference vulnerability.

[Injected faults](damage.csv) use the 24 preparations × nine endpoints from the initial 00 transition, once per code. All 216 isolated +4 changes on each of counters 2, 3 or 6 were refused by the checked mode, as were all 216 common outer +120° rotations. All 216 matched substitutions passed incorrectly. Reducing all three counters modulo four corrupted 192/216 unprotected two-counter words. The check still accepted 48 incorrect resets. A rotation of just the inspector can damage an old measurement while the new word passes. The invalid-sum test deliberately zeroes face 3. The counter reader can still return a word even though an old angle is no longer defined. A storage check does not certify the whole apparatus.

## Study boundaries

| Evidence | Unit and what was accessed |
|---|---|
| [Pilot](pilot14.mjs) | Extracted appendix run on the original local source and viewer, separately from the new studies. The supplied viewer hash matches. Its 2,304 registrations correspond to 192 distinct cached holds. |
| [Independent replacements](independence.mjs) | 24 seeded preparations with independent initial angular offsets and counter branches. For each of 81 ordered assignments per code, hold the first for 17 ticks, rewrite, compare intervention orders, advance 4,096 disconnected steps, serialize only the seven cells, reload and read. Counter changes, rotations, target and read labels are logged in [transitions](transitions.csv). The fully checked code also updates parity. |
| [Drive and observer checks](nine.json) | \(12^3\) initial counter triples × nine target pairs × twelve positions equals 186,624 comparisons. Maximum cosine difference was \(9.99\times10^{-16}\). Separate 256-tick trials compared shell, explicit memory and signed product on the same preparation with and without a write. [H, I and Z results](observers.csv) |
| [Guard](guard/README.md) | Real NGI 08 edits, two 325-tick radio exchanges, changing occupied tasks and strict rollback. These measure older behavior beyond the five fixture angles. |
| [Relay](relay/README.md) | Six-window registration and 360 local spring samples per teacher on the surviving receiver. Includes clipping, uncertainty, damaged teaching, deliberate slips, single-label delivery comparisons and the two-teacher study. |
| [Context selection](contexts.mjs) | Two registered lessons per receiver. Same favorite and supplied A/B selection. Independent payload stream after the teacher is removed. |
| [Changes of demand](traffic/README.md) | One lesson coded redundantly on a live guarded receiver. Matched traffic regimes, independent sign and noise draws per history, reuse across arms, contact check and recovery. Includes setup and undo costs. |
| [Projection](comparison.md) | Separate numerical test of the premise of the external simplex construction. No parameter from this test steers the clock. |

## Testing whether two lessons help

The NGI 13 bank is balanced among three favorites and two orderings with 32 histories each. A register receives only an ordered triple of measured counts, accepting a lead over the shortest count strictly greater than 14 ticks for a seven-tick uncertainty per count. The grader chooses the teacher pair to span all nine words in each of 32 batches. On the six unequal pairs the common favorite is the remaining route. On the three equal pairs the favorite alternates across batches. Both assignments use the measured choices. The grader never passes the teacher's reward history to the clock.

Each seven-face preparation holds for 4,096 free steps. The same seven faces then continue without resets for 40 turns of 360 ticks. The cue order is a fresh shuffle of 20 A and 20 B turns. Each turn contains 30 twelve-tick messages. An independent sender applies ±1% scale changes. The route supplies contact only if the corresponding window is open. The eligibility masks come from the prior geometry with size parameter 0.885. The simulated reader gets local noisy h and v with standard deviation \(10^{-9}\), exact local drive, packet timing, a fallback coin and two accumulated parity scores. It runs the NGI 13 impulse comparison. It sees neither the correct sign nor the environment's true contact mask.

The leading comparison is two live choices against A repeated for both. With equal context frequencies the two rare-label choices tie on **continuous expected contact** if only one fixed label can be used. A different strategy could sometimes do better. The test does not establish an optimum over all single-label decision rules. With two lessons the requested contact fraction was 18.17% compared with 15.22% using A twice. The resulting gain includes extra useful contact. It is not a demonstration of improved decoding per contact or of an advantage over numerical labels.

The primary scheduler changes timing at the shared zero-angle seam. In the initial [random-origin test](random_origin.csv) changes could happen at a discontinuous angle. That control scored 138,406 versus 134,958. It is kept separately and excluded from the main estimates. [Primary scores](scores.csv) give fractions. The bounds are the mean paired difference ±1.96 sample standard errors across 32 batch means, conditional on this reused teacher bank. The individual messages within each stream share state. These are exploratory simulation results. They offer no population-level guarantee.

## Replay

Use Node 24.24.0 in a Conda-enabled Command Prompt from this folder. Retain the earlier NGI study directories and the original toy checkout at their existing sibling paths.

~~~cmd
conda activate torment
node verify.mjs
node verify.mjs --pilot
node verify.mjs --all
~~~

The default audit checks aggregate accounting, each transition, the archived viewer hash, handoff extraction and exact offline viewer rebuild. The pilot option also repeats the appendix. The full command additionally recomputes both context schedules, the projection comparison, disconnected holds, relay, strict guards, visit replays and traffic evidence. It can take several minutes. Numerical checks compare saved text with normalized line endings or decompressed rows. Run each study as described in its own notes for smaller checks. The implementation used separate replays of the components. No regenerated evidence is written to earlier studies.

To rebuild the standalone page locally, run **node build.mjs**. The command **node browser.mjs** uses a new temporary Firefox profile on Windows, checks the interactive controls, and records desktop and mobile screenshots. The standalone page itself needs no server, internet access, or installation. The raw laboratory pulse captures are regenerated by the receiver programs. Saved rows contain counts, outcomes and diagnostics.
