# NGI 09 · Where can a score live?

**The old relative angles are occupied.** On a first update to an opinion, reusing them directly corrupted the learned boundary pair in 852 of 852 tested histories. In 218 histories at least one of the two protected signs changed. In 396 at least one of the four ±5° guard tests failed. The selective opinion update itself was numerically accurate. It was the older information that suffered.

[Per-checkpoint summary](summary.csv) · [Individual events](events.csv) · [Counter tests](counter.json) · [Program](coexist.mjs)

## Which coordinates are available?

For a settled Research 042 pair write $A,B$ for the complex collective amplitudes of its two faces. The three power readings extract the phase of $A\overline B$. If the pair rotates together by $\gamma$, that product is unchanged. This removes a coordinate per clock from any controller limited to the three powers. There are two independent differential phases left across the four original faces. NGI 08 uses the outer one for the bearing and the inner one for the signed opening. The first-write map $T$ also participates in the primary gains, margins and repair check. It was held fixed throughout each score trajectory. The experiment does not rule out alternative joint codes or fewer levels of precision.

The following probes were performed on the two [NGI 08 banks](../../NGI_08_20261225/README.md). All 2,048 initial decision masks matched the earlier clean logs. We analyzed the 438 original and 414 fresh histories with a successful guarded first edit. The first edit required a safe proposal followed by a successful 150 + 150 + 25 update spring exchange. The 1,196 other histories did not enter the coexistence study. This is a storage stress test with scripted outcomes. It does not measure the performance of the navigation policy.

| Placement | Added triads | Wrong score after first hold following an update | Changed boundaries | Failed guards | Ordinary undos restored |
|---|---:|---:|---:|---:|---:|
| Overwrite the two angles, then update | 0 | 0 | 852 | 696 | 0 |
| Use the present angles as the prior, then update | 0 | 0 | 852 | 396 | 0 |
| Common phase, fixed external reference | 0 | 0 | 0 | 0 | 852 |
| Common phase, independent unknown turns | 0 | 852 | 0 | 0 | 852 |
| Logarithmic norm ratio | 0 | 852 | 0 | 0 | 852 |
| Counter difference, quantized target only | 0 | 0 | 0 | 0 | 852 |
| One extra triad per clock, coupled scores | 2 | 0 | 0 | 0 | 852 |
| One extra triad per clock, local scores | 2 | 0 | 0 | 0 | 852 |
| Two entirely separate pairs | 4 | 0 | 0 | 0 | 852 |

- **Common phase.** These trials read the raw bearing of the second face, then rotate both old faces together to change it. That needs a reliable external orientation and access beyond the three power readings. The fixed-axis control retained the scores. An independent common turn on each clock changed them without affecting either old relative angle.
- **Norm ratio.** A scale operation set $\log(\|A_\mathrm{triad}\|/\|B_\mathrm{triad}\|)/0.1$ equal to the selected score. Free evolution erased the first update on every tested hold. Only settled states and this amplitude encoding were tested.
- **Counter offset.** Both counters increment modulo 12 on each update. Their difference can hold a discrete slot. This trial directly reset the counter of one face and read the two integers. Neither operation is a panel measurement. In the eleven-level code $x\in\{-1,-0.8,\ldots,1\}$, rounding each update to the nearest level with half steps away from zero leaves just five reachable scores from zero. The largest magnitude is 0.4. Even unlimited successes cannot cross the pilot's 0.6 threshold. Seven consecutive successes suffice with the continuous rule. [Exhaustive enumeration](counter.mjs) also tested physical consequences. A one-tick offset changed $z$ by up to 0.564 and height by 0.043. A shift of four or eight produced the same trajectories to roundoff because the $Z$-mode cosine repeats every four ticks. A raw counter write changes the clock schedule and cannot be treated as unoccupied analog memory.

## A six-triad experiment

One additional 042 triad $R$ per clock supplies a second local differential phase $\arg(R\overline B)$. Here $B$ is the existing second face. The 08 score-independent editing procedure moves the first face or changes $T$. Use the same three-power calculation on the new pairing. Only the new triads turn during score updates. Each added triad must co-rotate with the two old faces of its own clock. The new pairings, their registration and their actuation are explicit experimental additions. No extra physical tetrahedral face is assumed to exist.

Let $a,b$ be the two new local angles. In **twoExtra** the pilot uses $x_\pm=\cos(a\pm b)$. For a selected source $s$, form $q=(7x_s+y)/8$, $d=\operatorname{wrap}(\arccos(q)-a-sb)$ and turn the two new triads by $d/2$ and $sd/2$. This requires a central controller reading two angles. In **local**, use $x_+=\cos a$ and $x_-=\cos b$. Each update turns the corresponding added triad by the whole required angle. No cross-clock read is needed for that local update. Both designs require the source address and signed observation to be routed to the correct actuator. The **separate** control uses two new pairs with no old faces as references and applies the pilot formula.

All three designs retained the two scores and original guarded responses in every tested sequence. For each design there were 3,408 individual updates, 4,260 ordinary undo probes including initialization, and 852 final slip/repair/undo probes. The maximum score error across checkpoints was below $1.1\times 10^{-14}$. Every tested undo restored the two original primary gains and four nominal signs and kept the new scores within tolerance.

**The shared reference creates a common failure route.** At the second checkpoint a 5° slip of the new outer score triad damaged its score in all 852 cases while sparing the learned edges. A 5° slip of the original second face damaged both the stored score and the reconstructed edges in all 852. It cost 170 guard failures, including 44 histories with a lost protected sign. In these two controls the slip was independent of the common rotations. Restoring an old response does not certify that a score survived.

## Measurements, costs and reproduction

- All trials use live [historical 042 equations](../../../notebook/TriOcta_Lab/web/portal-math.js) in mode Z with the accumulator clamped. Each triad stores six real oscillator components, an integer counter and four other fields $z,m,h,v$. The original four triads and four entries of $T$ occupy 48 numerical fields. The six- and eight-triad configurations carry 70 and 92 fields respectively. Each 4,096-update interval takes 16,384, 24,576 or 32,768 single-triad updates. Separate score storage is not free.
- The learner receives a source sign and one signed observation. The fixed coefficient, public source addresses, sign conventions, setup rule, angle operations, control flow and transient readings remain external software. The two added bearings are calculated on demand. No old lessons or cached scores enter the scoring functions. The independent evaluator keeps the original signs, axes, expected phases, gains, score targets, schedule, perturbation draws and disposable probe copies. No learner reads the counterfactual results.
- Each trajectory starts with four supervised presentations, an update after each and an additional 4,096 free updates after presentations two and four. The first edit receives another 4,096 free updates. Score setup comes after that hold. Extra triads are initialized with 128 warm-up updates at setup. For $k=0$ initialize the scores. For $k=1,2,3,4$ apply $(s,y)=(+,+),(-,-),(+,-),(-,+)$ respectively. This tests selectivity in both directions and a change of evidence. The in-place control keeps its existing scores as the prior. Other continuous arms start from zero.
- Immediately after each operation, check the primary gains, four signs, guard and reconstructed endpoints. Then apply independent common rotations and a 4,096-update hold. Measure all quantities again. The fixed absolute control omits the common rotations. A failure is counted once per history and checkpoint per field. The endpoint test compares the reconstructed unquantized boundaries with their pre-intervention values modulo one turn. A missing inverse fails. The word-change field separately tracks the signed 8-bit width code. Error tolerance is $10^{-9}$. The guard checks all nominal and ±5° responses. The protected-loss field counts histories in which either nonprimary nominal sign failed.
- An independent probe at every checkpoint proposes the original unguarded, uncapped 08 undo, requires a live echo to act and checks the result after another 4,096 free updates. A second disposable probe at the final checkpoint first perturbs the outer first face by 50°–79° in either direction and uses the old signed repair estimator. It must find a candidate undo before changing the scoring copy. The output columns count response restoration and score retention independently. Each probe charges 150 communication ticks for a refused proposal or 325 for a confirmed attempt plus the hold. The CSV reports the counts. No probe modifies the main path.
- The direct memory interference test uses the deterministic schedule above. All 11 arms share the same initial states, requests and perturbation draws where applicable. No claim about long-term noisy performance, autonomous control or the native kernel follows from these probes.

Use Command Prompt from this folder with Node 24.24.0 and the sibling research folders installed.

~~~cmd
conda activate torment
node coexist.mjs
node counter.mjs
node verify.mjs
~~~

[Verifier](verify.mjs) reruns the tests in a temporary output directory and compares all three evidence files byte for byte.
