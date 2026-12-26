# NGI 20 · Three pin clocks and a mirrored phase reference

[Interactive instrument](Rhombi.html) · [Reproduction](#reproduction) · [Previous experiment](../NGI_19_Attention/README.md) · [Arrival pins](../NGI_21_Spring/README.md)

**The outer marks can track what left and the inner marks can track what should arrive.** The two faces also preserve the message under a common phase turn. An entirely different source can still give the same observation. The experiments separate timing, contents and origin.

## Try the instrument

* **Pin clocks** opens at tick 157. Press **Follow #142**. Seed 24 leaves lower A at 142, turns −120° around the outside and reaches upper C at 157. The pole reverses before a new launch at that same gap. Move the inner offset by one tick, then change the length of the alignment check.
* **Rhombi & lenses** starts at 30°. Choose **One panel** and switch between scales 0.82 and 0.84. Turn to 28.5° and 31.5° to see the two arc identities exchange. The inner ratio, fit, dimension in mm and camera are independent controls. Export a PNG or a 3,600-angle CSV. The width is a chosen measurement scale. No physical units were inferred from a run.
* **Phase reference** compares a shared turn with moving only one face. The dials illustrate the algebra. The tables use measured trajectories and include another clock deliberately aligned once.

In TriOcta Lab, open the cube controls and select **Rhombi & lenses** or **Pin clocks**. The Lab version of **Pin clocks** also links to the NGI 21 arrival study. For offline use, open **Rhombi.html** in a browser. The simulation does not feed observer decisions back into TORMENT.

## 1 · Where to put the pins

I used the three welded vertical seams on each shell, at azimuths 90°, 210° and 330°. Each seam lies between the upper and lower opening with the same letter. The pin is at the seam midpoint. A display spoke links the outer pin to the adjacent panel's support contact on the lower fit. The gap itself is the centroid of its three existing vertices. These spokes and the two banks of readouts are my placement convention. The wire paths and event times use the existing 047 Exchange observer. No forces act through the drawn spokes.

Gold hands track the letters of departures. Green hands track their expected destinations. Put one mark on each bank for each launch. For source j and observed direction b in {−1,+1}, the inner letter is (j+b) mod 3 at the opposite end. Service the due slot before writing the current departure. A blocked return expires on schedule. With the fixed 15-tick transit and at most one launch per tick, each hand needs 15 possible ages, distinct from the 12-tick gate rotation.

**Three paired dials suffice for route tracking under these assumptions.** In [the rotating mask implementation](tracking/dials.mjs) each bank has three 15-bit masks, 90 bits in all, plus synchronized updating and the known even/odd end convention. There are no seed IDs, old payloads or per-packet timestamps in those masks. The outer and inner letters recover the direction. A shared observer has access to both marks at launch. An isolated inner system would still need a way to obtain its expected marks.

Across 128 new runs, seeds 15100–15227, every one of 178,587 departures was assigned its proper due slot. Only 119,892 reached an eligible opening. Of those, 14,462 passed the standard 047 test against the evolving receiver. Just 272 flights retained both of their marks when each letter remembered only its last launch. Up to 15 flights were pending at once. The maximum on one outbound letter was nine, on one inbound letter fourteen.

### Can the clocks find an unknown dial offset?

The six masks provide a consistency check even when their relative angular zero is unknown. At each snapshot try the 15 cyclic offsets. Require the occupied ages to agree, and reject every offset for which the paired letters at any age are identical. The ±120° rule never routes a departure back to its own letter. Intersect the surviving sets over recent snapshots. The observer only identifies a correction for a unique candidate.

We rotated the inner masks by a fixed offset (7 × seed mod 15), spanning all 15 positions. The true inverse shift survived every snapshot. The trial label checks this after candidate construction. This is a constant display shift with intact marks and simultaneous readings. It does not model clock rate drift, dropped arrivals or independent recording mistakes.

| Available snapshots through the current deadline | Unique correct offsets | Unresolved |
|---|---:|---:|
| 1 | 119,482 | 59,105 |
| 3 | 163,997 | 14,590 |
| 15 | 178,481 | 106 |
| 60 | 178,526 | 61 |

**87,812 single snapshots resolved the offset even with all 15 slots occupied.** In these cases the empty spaces conveyed no alignment information. The rejection of same-letter pairings was sufficient. The longer tests retain a rolling history of candidate sets in addition to the dial masks. Windows overlap and the counts are deadlines, not independent clocks. The diagram shows the in-flight hands after service and the registration check immediately before service.

[Mask results](tracking/dials.csv) · [Queue, timing and payload controls](tracking/README.md) · [Seed 24](tracking/seed24.csv)

Optional launch storage gives a different test. Storing a normalized triad per pending flight and requiring squared overlap ≥ 1−10⁻¹⁰ kept every unchanged and quarter-turned packet and passed 35 neighbours. A perfect copy passed every time. This clean comparison assumes extra storage and no content noise.

## 2 · What changes when the rhombi line up?

The cube vertices are the eight sign triples times half-edge a. Adding tips ±2a along each cube axis makes twelve flat rhombi. A cube edge supplies each short diagonal and the same two endpoints anchor one lens. Looking down 0–7, their wire projections coincide. Of 10,800 finite panel poses, 18 showed centered faces and 10,782 had vertical edges in contact. The exact flat alignment is at 30° + 60°k in the breathing fit. Each flush face covers about 14.23% of its octagon.

The outer face is flush while the inner flat face still clears. The spherical lens bulges past the plane first. In units of outer width at 30°, the filled patch first touches at √(2/3) ≈ 0.816497 and the boundary at 2(√2−1) ≈ 0.828427. At 0.82, a closed circle passes through the patch interior while the 043 rim gate stays shut. At 0.84, two arcs of a single lens cross the octagon in four points. The first rim opens at 28.28005°, the filled patch at 27.00656°. The continuous window expands from 5.733% to 9.978% of a turn if the whole patch is counted. The usual 12-tick grid at this registration samples the same openings at 0.84. The extra interval gives no extra contacts on that grid.

The original gate still uses its rim. Filled-patch reach is an additional measurement. [Full proof and scan](rhombi/README.md) · [Recorded geometry](rhombi/checks.json)

## 3 · What does the mirrored phase protect?

For two nonzero collective sums define D = arg(S₁ conjugate(S₂)). Phase changes α and β send D to D + α − β modulo 2π. Any common phase change cancels. Equal rotations interpreted in opposite-handed frames can instead produce opposite phase shifts. Spatial inversion alone does not define this correspondence.

**Existing 042 pair.** Two independent receivers retain a signed ±1% input after 4,096 disconnected updates and 15 further flight ticks. Both accumulators remain disabled. The three panel powers recover their relative angle. The comparison receives both sums together, an added paired observation. All 512 signed trials survived a common 90° rotation. A quarter-turn on just one member lost all 512 tight angle matches. Another clock with the same sign passed 412 tests and matching the counter residues raised this to 512. At 10⁻⁷ rad per-face noise, 492 signed classifications survived but just four passed the 10⁻⁹ rad agreement tolerance. [Detailed experiment](pair/README.md)

**047 replay extension.** A normal return carries one triad. Here we explicitly supply a second member before the transmission turn. With zero complex drive, real graph and onsite coefficients, zero phase kick and no noise, the triad recurrence commutes with conjugation. We can therefore generate the conjugate companion exactly from the recorded state. This partner is constrained, unlike the two 042 receivers. Conjugating the already-rotated arrival would give the opposite phase turn and lose the cancellation.

The NGI 19 route is frozen before grading. Its original test requires shape ≥ 0.99, half-turn parity ≥ 0.995 and positive bearing squared ≥ 0.30. D is compared using cos(ΔD) ≥ 0.99. An additional paired check uses the two complex overlaps h and k between the current and graph-half-turned arriving members. It keeps shape and parity and requires (|h||k| + Re(h conjugate(k)))/2 ≥ 0.995. This cancels a common turn. In an exact conjugate pair before rotation the statistic equals Re(h)², so it cannot distinguish a reversal of sign.

| Payload on 88,398 new contacts | NGI 19 | D alone | Shape + parity + D | Paired half-turn |
|---|---:|---:|---:|---:|
| Own | 15,857 | 88,398 | 15,857 | 15,857 |
| Both +90° | 0 | 88,398 | 15,857 | 15,857 |
| First only +90° | 0 | 0 | 0 | 0 |
| Neighbour | 4,807 | 2,386 | 142 | 105 |
| Neighbour aligned once | — | 88,398 | 11,929 | 11,690 |

All 15,857 original genuine passes survived the shared turn. **A competing clock can align its differential angle once at the beginning and pass every D comparison.** This alternative preparation gives the competitor experimental access to the initial relative bearing. It does not see the future. The same result held across 76,059 earlier contacts. The 047 contact totals here differ from the pin replay because NGI 19 and 047 use different pole policies. Each row substitutes a complete stream, with all contacts held fixed.

[Source comparison](reference.csv) · [Matched-axis control](controls/README.md) · [Independent cross-check](controls/align.mjs)

**One triad at two times.** A separate [successive-return control](lag/README.md) kept 12,718 genuine pairs and 77 neighbour pairs under a common turn. With just ±0.00001° packet jitter only 1,744 genuine pairs survived. It needs a preceding return and very fine angular precision.

## Reproduction

Use a Conda-enabled Command Prompt here. The new scripts depend on NGI 18 and 19 recordings. When the recordings already exist, point SAMPLES at that folder and skip preparation. The runtime checks compare against the saved files. To regenerate tables in a fresh copy append --write to each experiment. Keep the order shown. The final two browser tests are optional on Windows with Firefox.

~~~cmd
conda activate torment
set "SAMPLES=%TEMP%\NGI20-traces"
python -B ..\NGI_18_Encounter\prepare.py "%SAMPLES%"
python -B ..\NGI_19_Attention\generate.py "%SAMPLES%" --final
python -B ..\NGI_19_Attention\generate.py "%SAMPLES%" --identity
python -B prepare.py "%SAMPLES%"
node rhombi/audit.mjs
node pair/pair.mjs
node reference.mjs "%SAMPLES%"
node controls/align.mjs "%SAMPLES%"
node lag/advance.mjs "%SAMPLES%"
node tracking/pins.mjs "%SAMPLES%"
node tracking/dials.mjs "%SAMPLES%"
python -B build.py --lab
node browser.mjs
python -B lab_smoke.py
~~~

The offline page bundles the 043 coordinate data and functions, the 047 path and the experiment tables. Run `python -B build.py --write` to rebuild it, adding `--lab` to refresh the two static Lab assets.
