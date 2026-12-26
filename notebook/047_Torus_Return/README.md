# 047 · Torus return

[Lean proofs and assumptions](../../lean/TORUS_RETURN.md) · [NGI 17 mirror experiment](../../experiments/NGI_17_Mirror/README.md) · [Lab manual](../TriOcta_Lab/README.md)

When two signals meet at a gap, can that meeting redirect the next flight? And can a receiver tell whether a signal resembles its own earlier state?

Open **Torus return** in TriOcta Lab or run [Start Return.cmd](../TriOcta_Lab/Start%20Return.cmd). Choose **Use seed 24** and **Exchange**. The cursor starts at the first reversal. Try **Next flip**, change the pole rule and compare the full replay. **Export ledger** saves the decisions for each tick.

![Seed 24 replay showing the lower pole reversing at gap C at tick 19](Return.png)

This experiment reads up to 5,000 saved samples. The triangular gaps and the three recorded Z vectors come from the existing model. The observer adds a torus, a winding path, two eligibility masks, a transport rule, two pole signs and a signature comparison. These are hypotheses about routing. A packet is one accounting unit. No field, physical magnetic reversal or energy transfer is inferred. The observer never changes the recorded state or the native update.

## Four ways to run it

| Mode | Departure | Return |
|---|---|---|
| Direct loop | From the top every five samples, cycling A, B, C | Same letter at the bottom |
| Winding | Same cadence, signed steps of 120° | Letter advances by the chosen number of steps modulo three |
| Z selection | The active end sends through the nearest eligible gap | An eligible arrival has priority and suppresses that departure |
| Exchange | The active end may send and receive on the same tick | A meeting at the same letter and end immediately reverses that end's pole by default |

The first two controls bypass both Z and the contact masks. In Exchange, a return at a different gap can occur alongside a launch without a reversal. Try **Both ends** to couple pole changes or **Disabled** to hold them fixed. The pole is read immediately after a meeting, so it can redirect the departure on that very tick. A packet already in flight keeps its original route. The signature decision occurs independently of the meeting.

### What the geometry fixes

In [the welded shell](../043_Monster_Cube/geometry.json) the three upper triangles have vertex triples (7,6,16), (4,5,13) and (11,12,17). Their lower partners are (0,1,15), (3,2,8) and (10,9,14). Number the gaps by j = 0, 1, 2. Their centroids have azimuth 90° + 120°j, radius g = 1/√6 and heights ±r with r = (1/√2 + 1/2)/3. Here g denotes a radius, separate from oscillator coupling.

I chose a major radius R = 2g. For the first and last tenth of a flight, radial segments connect the gap to its matching crown. For the middle 80%, q increases from zero to one. Given departure side σ = ±1 and signed step k, the [path](../TriOcta_Lab/web/return-flow.js) is

    ρ = R + r sin(πq)
    z = σ r cos(πq)
    θ = 90° + 120°(j + kq).

The middle segment obeys (ρ − R)² + z² = r² and reaches the opposite crown. The attachments and prescribed delay are design choices. The elapsed time is measured in recorded samples.

### What chooses each gap

In the routed modes, read the combined, macro or chiral Z vector at the current tick. Its vertical sign chooses the end. Its horizontal bearing chooses the nearest departure gap. Both the magnitude of its vertical component and its horizontal radius must exceed 10⁻⁹. A nonfinite vector is inactive. The end must have an open [arc gate](gates.md), and the gap must be within the selected angular tolerance of the bearing. The default 82° allows some neighboring arrivals. A due return is tested at its destination using the current vector. A blocked return expires immediately.

The arc gate opens equally on all three panels. Using it to enable the ports is a proposed rule. The three-panel geometry alone does not choose a letter. At scale 0.84, offsetting two independently fitted contact observers by 30° creates **twelve separate windows**, spanning 11.466% of a uniform revolution. Forcing a shared fit closes them all at this scale. Sampling every 30° from 0° hits all twelve, while starting at 15° misses every window. Use **One radius** and **Miss every opening** to see both effects.

## What happened on seed 24

The [32 replays](flow.csv) use the [saved run](../TriOcta_Lab/runs/20261224-221506-46baac/result.json). Defaults use a 15-tick flight, −120° before pole adjustment, 12 ticks per turn, combined Z, independent fits at 0.84, a turned upper observer at 30° and the relative shape test.

| Replay | Sent | In flight at end | Blocked | Accepted | Rejected | Reversals |
|---|---:|---:|---:|---:|---:|---:|
| Direct loop | 1,000 | 3 | 0 | 111 | 886 | 0 |
| Winding | 1,000 | 3 | 0 | 111 | 886 | 0 |
| Z selection | 148 | 0 | 52 | 70 | 26 | 0 |
| Exchange | 244 | 0 | 148 | 70 | 26 | 71 |
| Exchange, fixed poles | 244 | 0 | 148 | 70 | 26 | 0 |
| Exchange, reverse both poles | 244 | 0 | 237 | 0 | 7 | 5 |

At tick 19 the packet from tick 4 reaches lower C while lower C launches. The lower sign reverses immediately, directing the outgoing packet to upper A. The incoming relative score is about 0.475, below the 0.99 cutoff. The receiver rejects the contents even though the meeting changed the route.

Of 96 eligible arrivals, 71 met a departure at the same gap and 25 at a different gap. Holding the poles fixed gave exactly the same aggregate acceptance here. Reversing both reduced arrivals to seven. At delay 30 the two ends never aligned for a return on the default grid. The chiral-only run made no launches. These outcomes depend on phase registration and the particular trajectory. At every tick, launches equal in-flight units plus blocked, unreadable, accepted and rejected returns. No packet retries.

### Why 71 reversals can leave reception unchanged

The [delay sweep](delays.csv) compares each pole rule with fixed poles at all 120 delays, both starting bearings and three distinct endpoint steps. The [test](../TriOcta_Lab/tests/return-delays.mjs) checks 1,440 paired comparisons. Only the initial bearing changes between the two calendars. The **relative** offset remains 30°.

At **start 0°**, every eligible upper tick on this recording is 0 modulo 4 and every eligible lower tick is 3 modulo 4. This is an observed inclusion. Some ticks in those classes are inactive. To cross from upper to lower the delay must be 3 modulo 4. The other direction requires 1 modulo 4. With a fixed delay, every possible meeting is therefore at the receiving end, and a local flip leaves the only viable source end alone. The same argument applies to any recording with those two timing constraints.

At delay 15 all 71 reversals occur below. There are 74 redirected launches. Every redirected arrival is blocked with either setting. The comparison found **zero gained or lost arrivals at every delay** for the local rule at this starting angle. Reversing both poles can affect the viable source.

At **start 30°**, the same recorded Z and the same gate widths yield a different set of eligible ticks. Choose **Start at 30°** under **What did the reversal change?** to inspect it on seed 24. At delay 15 and initial step −120°, both runs launch 2,268 packets.

| Pole rule | Eligible arrivals | Relative matches |
|---|---:|---:|
| Fixed | 1,160 | 231 |
| Meeting end | 1,576 | 215 |
| Both ends | 1,522 | 175 |

Local reversals add 489 eligible packets and lose 73. Despite 416 more arrivals, 16 fewer clear the signature test. The starting angle also changes the number of launches, so compare pole rules **within** a calendar. On this second calendar the local rule increases arrivals for every odd delay with step −120°, decreases them for every odd delay with step +120° and has no endpoint effect at step zero. Even delays miss the opposite end throughout both aligned grids. This is a replay on one trajectory, with no independent population estimate.

## What the receiver can learn

* [Recognition](identity.md) compares intact incoming triads with the receiver's current state, without source labels. Pooled short-delay balanced accuracy was 52.79% using relative shape, 73.41% with delay parity and 85.65% with a shared phase reference. At 4,096 updates parity fell to 50.63%. Exact copies are indistinguishable. Even a cyclically relabelled payload was accepted 77 times here, against 70 for the original. Acceptance alone is weak evidence of identity.
* **Which openings carry a message?** in the Lab reports a separate NGI 17 spring experiment. A 37-site vertex test gives six runs with twelve boundaries under turnover and a 30° offset. In the uncued trial that change raised accuracy from 59.27% to 67.36% while using more active ticks. With equal realized access the difference was ten extra correct signs in 230,400. Trimming contacts to central stretches preserved a 0.631 percentage point gain with an additional timing rule. The twelve arc windows above do not reproduce the artificial twelve-position switching schedule.

## Reproduce

From the [Lab directory](../TriOcta_Lab/README.md) in a Conda-enabled Command Prompt with Node 24, run

~~~cmd
conda activate torment
node tests/return-flow.mjs
node tests/return-delays.mjs
node tests/return-gates.mjs
node tests/return-identity.mjs
node tests/return-results.mjs
~~~

The flow check compares six port centroids, 78 signed paths and 32 complete ledgers against the archived aggregate table. The gate check evaluates nearly five million directed arcs against the finite panel geometry. The identity check regenerates the sample data in memory. The results check compares the viewer's tables with the archived experiments. Use a separate checkout for regeneration with `--write`.
