# Tri-Octagon geometry

**Eight offline labs, research notes and 856 Lean results** · Hilmir Frímann Halldórsson · 1 January 2027

**Companion study** · [Two forward clocks and the eleventh step](forward11/README.md) · [Download the clock lab](https://github.com/pzychozen/tri-octagon-toy-kernel/raw/refs/heads/main/notebook/geometry/forward11/Forward11.html). Its 39 Lean results and replay are separate from the eight-lab collection below.

A moving triangle has two equally good observation points. If the triangle comes back, must each point come back to its own place? The [3B study](exchange/README.md) gives two ways to join **exactly the same recorded triangles**. One exchanges the points. The other returns them.

[Two families and the order of a journey](families/README.md) · [How many states remember the winding?](families/States.md) · [Counting the journeys](families/Counting.md)

[Where the three zeros meet](zeros/README.md) · [How three octagons give two twelves](zeros/Twelves.md) · [Why 33 − 9 matches the level count](zeros/Span.md)

[Download the 3B clock lab](https://github.com/pzychozen/tri-octagon-toy-kernel/raw/refs/heads/main/notebook/geometry/exchange/The_3B_Clock.html) · [Read the five-page paper](exchange/output/pdf/When_the_observer_changes_sides.pdf) · [Browse the Lean proofs](lean/README.md)

Save a lab as HTML and open it in a browser. GitHub’s file view shows the source. Each lab includes its own data, so the experiments work offline.

## Start with a question

| Question | Research | What to try |
|---|---|---|
| Can two kinds of crossing remember a whole turn? | [Two families](families/README.md) · [The minimum number of states](families/States.md) | [Lab 08](families/Two_Families.html) — compare paths I and III, then the two closest 3B schedules. |
| Can the same counts give different outcomes? | [Three zeros and the two observers](zeros/README.md) · [The full clock range](zeros/Order.md) | [Three zeros](zeros/Three_Zeros_3B.html) — choose **B = C → All six**. |
| How do 24 levels fit between 9 and 33? | [Three octagons and two twelves](zeros/Twelves.md) · [The all-step rank theorem](zeros/Span.md) | [Two twelves](zeros/Two_Twelves.html) — compare both rims, then switch between rank and band. |
| Why does the step 309 appear? | [Four marks and the sharp bound](309/README.md) · [Phase response](309/Phase.md) | [Four phases](309/lab.html) — choose 60°, then apply the first update. |
| Why do 441 and 900 go together? | [Square steps and a counting law](441/README.md) | [Earlier comparison](../SRG_33/euler/transitions/README.md) · [Run the integer check](441/reopening.py) |
| Why can one triangle have two optimal observation points? | [Vesica and the twelfth](vesica-g/README.md) · [First entry](vesica-g/First.md) | [Two origins](vesica-g/lab.html) — move from the centroid to the midpoint. |
| Do both halves of the diamond behave alike? | [The shared point and the fold](exchange/proof/Fold.md) · [Visits to both windows](exchange/proof/Cycle.md) | [Both halves](exchange/Diamond_Reviewed.html) — compare the two reconstructions on tab 05. |
| When does the moving point reach a diagonal? | [The relative 45° test](exchange/source/README.md) | [Where 45° appears](exchange/source/Where_45_Appears.html) — compare stages with chords on 3B. |
| Does the geometry pick eight directions? | [The clock inside 3B](exchange/README.md) · [The sharp timing boundary](exchange/proof/Paths.md) | [The 3B clock](exchange/The_3B_Clock.html) — compare 3.6% and 3.7%, then select **Find the octagon → All sides**. |

![Changing the observer clock in the 3B laboratory](exchange/clock.png)

## How to read the results

The [native update](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex) specifies a simultaneous amplitude calculation followed by simultaneous phase kicks. The geometry compares what an observer can recover from those states. Motion inside a step needs an additional convention.

* A single marked side and two squared-length comparisons select an octagon of directions. Applying those comparisons to all three sides selects 24 directions. These directions accumulate over a path.
* The three relative returns in the observer paper are unstable and unreachable from the usual low-amplitude vesica starts. The attracting two-cycle of those starts returns each label under both tested reconstructions.
* The proposed spatial fold, a perpendicular direction in the observation plane and the [welded octagon shell](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_C) are distinct constructions.

For the earlier circle arithmetic see [Three starts and one observable height](../SRG_33/README.md), [Euler overcount](../SRG_33/euler/README.md) and [the transition from four starts to three](../SRG_33/euler/transitions/README.md).

## Reproduce the collection

From the repository root, use Python 3.11 with NumPy, python-flint 0.9.0 and mpmath 1.3.0. In Anaconda Prompt the following commands use the Lab environment. Skip the installation command if the packages are present.

~~~bat
conda activate torment
python -m pip install python-flint==0.9.0 mpmath==1.3.0 numpy
python -B notebook/geometry/replay.py
~~~

The [numerical replay](replay.py) checks the [file manifest](SHA256SUMS) before running in a temporary directory. It compares regenerated visits and event brackets with the recorded tables. See [the interval calculations](exchange/REPLAY.md) for the exact distinction between enclosures and display values.

Run the separate [Lean verification](lean/README.md) against the pinned mathematical kernel. The suite counts named results including supporting lemmas, with the supplied diagonal proof counted once. The [audit record](lean/checked.txt) lists the coverage by module.

Geometry, original questions and research direction by Hilmir Frímann Halldórsson. This collection combines the supplied mathematical explorations with independent derivations, counterexamples, formal proofs and numerical checks by Codex. Earlier source and method credits are retained in the individual notes.
