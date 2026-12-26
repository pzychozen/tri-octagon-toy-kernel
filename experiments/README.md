# Tri-Octagon clock experiments

**Follow a single flight.** Open [the pin clocks](NGI_20_Mirrors/Rhombi.html#pins) in your local checkout. The outer clock records an exit and forecasts where the packet should arrive. In [Arrival pins](NGI_21_Spring/Listening.html) the inner reader works backward from observations. Use **Spring link** to inspect the timing exchange.

**Start with [Which lesson fits?](NGI_15_20261226/README.md)** Open [Rhythm.html](NGI_15_20261226/Rhythm.html) from your local checkout. GitHub shows the source of HTML files. Each interactive report opens in a browser without a server.

These are standalone mathematical simulations. They give readers, writers, sensors and memory locations explicit roles. The [native kernel](../lean/KERNEL.md) and [Lab](../notebook/TriOcta_Lab/README.md) have separate entry points. None of the experiments installs an agent, uses live data or trains a production model.

| Study | Test | Interactive report |
|---|---|---|
| [05](NGI_05_20261225/README.md) | Can a correction preserve older answers? | [Continuous receiver](NGI_05_20261225/continuous/METHODS.md) |
| [06](NGI_06_20261225/README.md) | Store the two limits of an allowed correction | [Inspect the edges](NGI_06_20261225/Inspect_edges.html) |
| [07](NGI_07_20261225/README.md) | Communicate a width by timing a contact | [Gate duration](NGI_07_20261225/Gate_duration.html) |
| [08](NGI_08_20261225/README.md) | Echo a message before committing | [Return trip](NGI_08_20261225/Return_trip.html) |
| [09](NGI_09_20261225/README.md) | Infer orientation and detect surprises | [Six openings](NGI_09_20261225/Six_openings.html) |
| [10](NGI_10_20261225/README.md) | Temporarily question an adviser | [Doubt, with corrected explanation](NGI_11_20261226/Doubt_corrected.html) |
| [11](NGI_11_20261226/README.md) | Estimate the reliability of the inspector | [Inspector](NGI_11_20261226/Inspector.html) |
| [12](NGI_12_20261226/README.md) | Allocate contact time among 37 points | [Thirty-seven](NGI_12_20261226/ThirtySeven.html) |
| [13](NGI_13_20261226/README.md) | Teach another clock how to move | [Relay](NGI_13_20261226/Relay.html) |
| [14](NGI_14_20261226/README.md) | Reuse counter positions to hold two lessons | [Nine states](NGI_14_20261226/Nine.html) |
| [15](NGI_15_20261226/guard/README.md) | Choose a lesson using spring contacts | [When the rhythm changes](NGI_15_20261226/Rhythm.html) |
| [16](NGI_15_20261226/prediction/README.md) | Pause predictions while retaining both lessons | [Policy comparison](NGI_15_20261226/Rhythm.html) |
| [17](NGI_17_Mirror/README.md) | Does turning the upper half over improve reception at equal contact cost? | [Torus return](../notebook/047_Torus_Return/README.md) · [Proofs](../lean/TORUS_RETURN.md) |
| [18](NGI_18_Encounter/README.md) | Can a rejected message change a later route? | [Pole reversal](NGI_18_Encounter/Encounter.html) |
| [19](NGI_19_Attention/README.md) | When is it worth checking a quiet route again? | [Listening again](NGI_19_Attention/Listen.html) |
| [20](NGI_20_Mirrors/README.md) | Compare the pin clocks, rhombic faces and mirrored phase readings | [Rhombi and lenses](NGI_20_Mirrors/Rhombi.html) |
| [21](NGI_21_Spring/README.md) | Recover a departure gap and estimate the relative clock offset through the spring | [Arrival pins and spring link](NGI_21_Spring/Listening.html) |
| [22](NGI_22_Recovery/README.md) | Reconstruct missing events with the upper observer completely blind | [Missing events](NGI_22_Recovery/Recovery.html) |
| [23](NGI_23_Clocks/README.md) | Track uncertain pole changes with separately prepared clocks | [After silence](NGI_23_Clocks/After_silence.html) |
| [24](NGI_24_Influence/README.md) | Test whether a withheld launch changes the return | [Influence](NGI_24_Influence/Influence.html) |
| [25](NGI_25_Doubt/README.md) | Decide when another attempt is worth paying for | [One more opening](NGI_25_Doubt/Doubt.html) |
| [26](NGI_26/README.md) | Compare the original forecast with a later revision | [Changing futures](NGI_26/Echo.html) |
| [27](NGI_27/README.md) | Measure the cost of learning from a hold | [Three schedules](NGI_27/probe.csv) · [Pilot audit](NGI_27/REPLAY.md) |
| [28](NGI_28/README.md) | Keep the outer clock steady and choose the inner reading | [Offbeat](NGI_28/Offbeat.html) · [Omission test](NGI_28/transfer/README.md) |

## Reproduction

Use Node 24, tested with 24.24.0. Run commands from each study's own folder. For a first check, open Command Prompt in the project root.

~~~cmd
cd experiments\NGI_14_20261226
node verify.mjs --pilot
~~~

Use the local report in each folder for its own controls and commands. The numerical tables are included so a reader can inspect failures and individual preparations without running the full scans. Some commands regenerate evidence. Run them on a separate checkout if comparing files.

The dated NGI documents preserve original hypotheses and pilot designs. Read the accompanying results for corrections and scope. Relative imports point into this distribution. A few original-source audits require external materials, including the private NGI 05 archive and the separate BV19 arrays used for the [count comparison](NGI_11_20261226/counts/README.md). Those inputs, the author's private reference manual and working conversations are excluded. The stored counts alone establish no causal relationship between the two studies.

[Learning and attention proofs](../lean/NGI_FOCUS.md) · [Pin clocks and timing proofs](../lean/LISTENING.md) · [Research notebook](../notebook/START_HERE.md)
