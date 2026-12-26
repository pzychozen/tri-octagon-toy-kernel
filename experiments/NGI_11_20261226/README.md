# NGI 11 · Who checks the inspector?

[Open the interactive study](Inspector.html) · [Methods and limits](methods.md) · [Handoff](NGI_11.md) · [Corrected NGI 10 viewer](Doubt_corrected.html) · [Separate 33 / 37 / 666 investigation](counts/README.md)

**A’s experience can change B’s next decision before B supplies a new outcome, while B’s stored opinion stays intact.** The strongest benefit required many observations from A and a shared change in inspector quality. The clocks can learn that two quality signals move together. They cannot infer a unique inspector identity from those movements alone.

The experiments are local simulations. The native kernel, prior studies, accepted reference, Lab and public repository remain unchanged. No training data or settings were applied to a deployed character.

## Watch a single decision

Open **A teaches B**, history 0. Both receivers have the same pre-existing B opinion, −0.0015826225. Both see the same recommendation and the same spring word, 623. Only A's prior experience differs.

| A's inspector | Measured seventh angle | B's action before seeing its outcome |
|---|---:|---|
| 95% | 35.049° | Buy a check, take road +1 |
| 70% | 29.725° | Skip, take road −1 |

In [25 of 32 paired cases](guard/transfer.csv), A's evidence changed B's inspection decision. B's opinion drift stayed below 3.4 × 10⁻¹⁵ radians. All 10,816 clean relay decisions matched the scalar control. All 88 original guarded edits passed undo. Each visit included 4,096 disconnected updates. The stress test deliberately creates many A inspections. It assumes one inspector, registered panels and aligned windows. The seventh triad replaces the NGI 10 provisional vote register. [Signal costs, precision and failed controls](guard/README.md)

## When transfer helps and when it hurts

In a separate [matched decision experiment](transfer/README.md), every policy had the same first B opportunity per history. A had already paid for 256 observations. A's moving calibration chose 9,684 inspections across 16,384 B decisions. I compared those purchases with the same number reassigned within adjacent pairs of histories. No B outcome was available at decision time.

| Inspector qualities | Errors using A | Errors after shuffling | Mistakes saved |
|---|---:|---:|---:|
| Shared | 2,222 | 2,907 | **685** |
| Independent | 2,837 | 2,880 | 43 |
| Opposite | 3,506 | 2,863 | **−643** |

The independent difference is inconclusive. The shuffle was an exploratory control. In the planned test with exactly 8,192 inspections the shared case made **2,617 errors versus 3,088** for random allocation. When B secretly received a strong replacement, blind pooling cost an extra 0.03864 ± 0.00228 per first B decision relative to the frozen check rule. [Raw comparisons](transfer/single.csv) · [Equal budgets](transfer/budget.csv) · [Shuffle](transfer/shuffle.csv)

**The acquisition cost is decisive.** The 256 checks cost 25.6 units per A history at price 0.10. The shared benefit on the next B decision alone was 0.04694 ± 0.00290 units against the frozen policy. Paying solely for that decision would be a loss. With ordinary invitations A bought 5.48 checks on average over 256 visits, and the apparent transfer saving fell to 0.00007 ± 0.00034. Treat the result as evidence for reuse when the observations are already available.

## Can the geometry learn to resize and rotate its inspection regions?

Yes, under an explicitly added learning rule. All six boundaries began at zero width without a gain table. Random purchases and skips near a boundary supplied single-road evidence. The edges moved apart or together, and unequal motion shifted the center.

| Average full width | Strong inspector | Weak inspector | Strong again |
|---|---:|---:|---:|
| No prior surprises | 8.22° | 1.72° | 8.13° |
| Two surprises | 0.60° | 0.21° | 0.76° |
| Three surprises | 3.41° | 5.24° | 10.09° |

The first region shrank and reopened in **32/32 streams**. The three-surprise region widened even during the weak block. Rare observations left little evidence near some edges. An asymmetric test deliberately shifted the valuable directions. All three regions rotated. The first center reached +3.28° and later −2.03° for targets of +2.5° and −2.5°. The direction was useful on the first shift, but overshoot and lag hurt on reversal.

Across 9,992,422 ordinary visits per policy, the movable rule bought 322,884 fewer checks and made 39,129 more mistakes. Its total loss was 560,402.3 against 553,561.7 for the frozen rule, **1.24% higher**. Holding centers fixed also cost slightly less. A separate local nine-triad replay, with six endpoint coordinates, two opinion coordinates and a reference, matched all 5,066 scalar decisions through the holds. The added coordinates and arithmetic are resources. [Learning rule and controls](shape/README.md)

## Could the clocks discover a common inspector?

We withheld the inspector labels. The detector compared 31 changes in measured angles over 32 windows. A match required a strong simultaneous movement score and a better match than every circular shift tested. A new batch of A-only evidence then informed a first B decision. This is a separate experiment with additional measurement history. The six or seven historical faces do not silently provide that history.

| Paid checks per adviser per window | Links, shared quality | Links, independent quality |
|---:|---:|---:|
| 16 | 181/512 | 10/512 |
| 48 | 464/512 | 5/512 |
| 128 | 512/512 | 5/512 |

Two independent inspectors with exactly synchronized reliability schedules gave **identical observable records** to one shared inspector. A common bias on tied roads also triggered 512/512 matches even though both true qualities stayed fixed. A hidden detachment immediately after calibration made the inferred rule worse than always checking by 0.114 ± 0.020 per first B decision in the high-evidence arm.

An additional [continuous-angle experiment](sparse.csv) used two copies of the handoff update. With roughly 5.6 ordinary checks per adviser per window it linked 10/256 shared cases. With about 90.5 checks it linked 251/256. No identity labels were given. [Three-face implementation replay](phase.json) · [All association tests](link_summary.csv)

## Checking the handoff

* [The supplied pilot](pilot.txt) reproduced 103,738 matched decisions, 4,146 long holds and a mean cost change of −0.04788 ± 0.03598 per history against frozen regions. This leaves the overall saving uncertain. Removing the zero tolerance reproduced the first inspection disagreement at history 3, event 133.
* In the [two matching paid worlds](price.json), the paid records were identical and both gave an estimated 89.82% inspector accuracy. After randomly withholding about 10% of planned purchases, estimated net check value was **−0.1009** in one world and **+0.1002** in the other. The inspector angle cannot determine check value alone.
* **Correction to NGI 10.** I previously said the lasting branch had only one working road at visit 27. In the [generator](../NGI_10_20261225/trial/run.mjs#L62), a tie ignores the road field. Both matched rows have tie = 1 and arrival = 1, so either road worked in both branches. The next three observations still diverge. The corrected copy checks all 39 displayed records against the source and preserves the embedded data. [Evidence](source.json)

I would keep the gradual opinion update as the reference. The new results support experimental reuse of calibration evidence when it is plentiful, recent and demonstrably predictive. They supply no reason to merge the two adviser opinions or to claim an advantage over matched scalar arithmetic.

## Reproduce locally

From a Conda-enabled Command Prompt in this folder, with Node 24.24.0 and the existing sibling research directories available, run

~~~cmd
conda activate torment
node repeat.mjs
~~~

The [verifier](repeat.mjs) replays the supplied pilot, the guard, transfer and moving-boundary studies, the identification controls and both offline viewers. It checks 12 root artifacts by SHA-256, the supplied pilot output and the original source identities. The three substudies check their own 19 evidence files. The independent [geometric comparison](counts/README.md) has three further read-only checks.
