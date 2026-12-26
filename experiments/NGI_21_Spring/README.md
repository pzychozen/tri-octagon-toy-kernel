# NGI 21 · Listening at the gaps

[Open the two instruments](Listening.html) · [Pin clocks and lenses](../NGI_20_Mirrors/README.md) · [Incoming pin tests](pilot/README.md) · [Departure inference](origin/README.md) · [Gate timing](duration/README.md)

**The inner reader can trace an observed return back to its departure gap without a departure ledger.** It needs the route law, a known flight time and enough local observations. It can also estimate its display offset from the other clock through the existing spring. That second result requires deliberate signaling.

## Start with seed 24

Open Listening.html from the checkout or choose **Cube geometry → Pin clocks → Arrival pins** in the Lab. Hide the outer records. Switch between ticks **2,204** and **2,258**. Each return is rejected. Each ends with a positive lower pole. The bearings differ by under two millionths of a degree.

| Arrival tick | Bearing | Observed change | Arrival | Launch tick | Launch pole | Inferred exit |
|---:|---:|---|---|---:|---:|---|
| 2,204 | 46.642604° | + → + | Lower C | 2,189 | −1 | Upper B |
| 2,258 | 46.642603° | − → + | Lower A | 2,243 | +1 | Upper B |

Switch the source method to **Current pole only**. The second return now points to upper C. The relevant sign is the one in effect **when the packet left**. Revealing the outer records checks the answer. The viewer replays fixed experiments and leaves the running model untouched.

## How much can the receiver infer?

Use 047 Exchange with the 30° start, 82° reach, local reversals and a fixed flight of 15 ticks. Each of 256 preparations contributes 5,000 ticks. The two seed ranges are 15100–15227 and 25100–25227. The 220,844 eligible contacts include 194,566 content rejections. Seed 24 is a separate illustration. Contacts in a trajectory are correlated.

A, B and C are numbered 0, 1 and 2. Within the 44° overlap a transition indicates that the nearest pin received the return. Holding means the other candidate received it. This uses information already supplied by the meeting rule, which compares the arriving gap with the active gap. Ignoring the transition and always choosing the nearest pin gives 71,289 wrong arrivals.

For arrival letter d at t and the opposite end’s post-update pole p at k = t − 15, the signed turn was −p. Thus the launch letter is **(d + p) mod 3**. Start both signs at +1 and count local changes through k. Both ends are visible to this inner observer. Only the grader gets the departure list.

| Local information | Correct exits | Wrong | Unresolved |
|---|---:|---:|---:|
| Time, end and raw bearing alone, known starting signs | 137,196 | 0 | 83,648 |
| Same, hidden starting signs | 133,788 | 0 | 87,056 |
| Time, end and correct arrival letter alone, immediate | 24,434 | 0 | 196,410 |
| Same with up to 15 more ticks of evidence | 176,563 | 0 | 44,281 |
| Same with the entire remaining trace | 177,568 | 0 | 43,276 |
| Bearing and changes, hidden starting signs, online calibration | 195,972 | 0 | 24,872 |
| Bearing and changes, both starting signs known | 220,844 | 0 | 0 |
| Use current signs instead | 122,464 | 98,380 | 0 |

The first two rows exclude arrival labels and transition readings. The letters-only control grants correct arrival letters and discards the raw bearing. These instruments have different information. The conservative methods can keep more possibilities than are physically realizable. Their counts are achieved recoveries, not optimality claims. A reconstructed route does not establish who created a message. A blocked flight can leave no record at all.

**Gaps in the history matter.** When 25% of the entire contact readings were erased, holding a missing sign fixed gave 73,746 wrong exits on 165,335 seen contacts. When contacts survive at both k and t, the nearest pin at k supplies the actual exit. The pair also gives p = exit − arrival modulo 3, represented as ±1. Resetting the delayed sign on those pairs reduced mistakes to 26,906. Answering only on linked pairs gave 71,665 correct and zero wrong, with 93,670 declined. The [bearing and repair tests](origin/bearing.mjs) include a constructed ambiguity.

## Can a gate replace the separate report link?

The [replayed pilot](pilot/README.md) used a direct report of 15 two-bit symbols and a four-bit reply. In the new [experiment](channel.mjs), the only quantity crossing between two isolated 042 oscillators is the spring force. Each reader estimates contact from its own motion using the NGI 07 residual

    E = v′ − 0.8 v − 0.05 z′ + 0.30 (h − target).

A measured magnitude above 0.0003718742 counts as open. The local Z drive is known. Independent Gaussian errors are added to h, v and v′, with standard deviation 10⁻⁹ unless varied. The two accumulators stay clamped. A separate 047 trajectory supplies a departure forecast and local events. Its motion receives no feedback.

The bank holds the last 15 observations indexed by the inner display. Zero means no mark. The outer clock stores forecast arrivals from its own departures. It tests all 15 display offsets against its rolling history. For any one report a single waiting time from 0 to 14 must explain all included marks. The intersection of the surviving sets is carried forward. A unique shift earns a reply from 0 through 14. A reply of 15 asks the receiver to wait. A contradiction is unresolved. The correction is scored at reception without changing either oscillator.

* **Duration.** Four scale settings produce contact patterns 000100, 001100, 001110 and 011110 on a six-tick 60° sweep. Each conveys two bits. Framing adds a start, a weighted sum modulo four and an end. One report and reply occupy 108 + 30 updates.
* **Reserved openings.** Keep the 0.84 scale and the alternating lower and upper 047 opportunities. Enable the spring for a one and suppress it for a zero. Use opposite ends for opposite directions. The framed cost is 68 + 16 updates.

The receiver starts from the first measured pulse. Neither reader receives the other display, frame start, gate mask or report as an additional input. A separate protocol specifies framing, the direction switch and sender actuation. Both clocks advance at the same rate. The bounded waits occur **before** transmitting, with the force applied on that update. The inner side takes up to four snapshots beginning at tick 29, spaced 180 ticks apart. This differs from the pilot’s 30-tick interval.

| Additional 128 preparations | Duration correct / wrong / wait | Reserved correct / wrong / wait |
|---|---:|---:|
| Clean arrivals | 120 / 0 / 8 | 119 / 0 / 9 |
| 25% observations lost | 116 / 0 / 12 | 115 / 0 / 13 |
| 50% observations lost | 103 / 0 / 25 | 100 / 0 / 28 |
| Spring disabled | 0 / 0 / 128 | 0 / 0 / 128 |
| Nearest pin only | 30 / 1 / 97 | 29 / 1 / 98 |
| Error standard deviation 0.0001 | 37 / 0 / 91 | 92 / 3 / 33 |
| Error standard deviation 0.0003 | 0 / 0 / 128 | 1 / 9 / 118 |

In the first cohort each clean method aligned 127 of 128. In the second, median correct reply ticks were 182 and 128 respectively. For clean duration signaling the spring carried all 189 reports and replies, totaling 6,426 content bits, 7,733 enabled updates and 68,322 residual readings. Eight runs still lacked a unique shift. Noise can manufacture false frames. A short checksum does not guarantee correctness. [Summary](summary.csv) · [Per-run records](wire.csv) · [Seed 25100 exchange](timeline.csv).

## If only the display offset matters

A simpler [35-tick NGI 07 sweep](duration/README.md) transmits slot j using 2(j+1) open samples. One sweep with known latency aligned all 3,375 tested combinations. A reciprocal pair with unknown equal transit delays also recovered all 3,375 at the initiator. Assuming equal delays across the full ordered delay grid caused 1,470 wrong corrections. The cautious reader answered 30 correctly and declined 3,345.

At fixed scale, reserving a single lower opening when the sender reads zero worked in 1,920 of 1,920 trials with known latency. Fifteen display slots and two ticks per lower opportunity are coprime. The opportunity recurs every 30 ticks. One unaccounted tick made every correction wrong. The ordinary opening sequence by itself does not convey an arbitrary clock origin.

## Reproduction

The [Lean proof guide](../../lean/LISTENING.md) covers the conditional mathematics of reversal parity, departure recovery, the spring residual and timing ambiguity. The experimental counts come from the replays below.

Use Node 24 and a Conda-enabled Command Prompt in this folder. Choose a new scratch path for the recordings. The numeric programs check the supplied evidence by default. Add --write to regenerate it.

~~~cmd
conda activate torment
set "SAMPLES=%TEMP%\tri-octagon-ngi21-%RANDOM%"
python -B prepare.py "%SAMPLES%" --all
node pilot/stress.mjs "%SAMPLES%"
python -B pilot/replay.py "%SAMPLES%"
node origin/origin.mjs "%SAMPLES%"
node origin/bearing.mjs "%SAMPLES%"
node duration/duration.mjs
node duration/marker.mjs "%SAMPLES%"
node channel.mjs "%SAMPLES%"
node trace.mjs "%SAMPLES%"
python -B build.py --lab
~~~

Open Listening.html directly. The optional Firefox checks use a disposable profile, the Windows default installation path and a free local port 49852. Use `node browser.mjs` for the offline page and `python -B lab_smoke.py` for the Lab. The local playback files are built separately from the numeric replays.
