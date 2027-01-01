# Geometry proofs

[Geometry collection](../README.md) · [Sources](modules/) · [Verification transcript](checked.txt) · [Verifier](verify.py)

The geometry suite has **856 named theorems across 77 modules**. It includes 475 results from the preceding observer review, 85 from the diagonal and substep study, 61 additional phase, host and four-zero results, 31 square-step results, 124 results in the three zeros, two twelves and rank study, and 80 results in the two-family study. These last 80 include the 17 supplied statements once. Counts include supporting lemmas. The suite imports the existing TriOcta Lab kernel. It has its own build and audit, so these counts are separate from the default kernel inventory.

## Reading paths

| Question | Start here |
|---|---|
| What survives after removing side names? | [Supplied discrete proofs](modules/TwoFamilies.lean), [Unique cancellation](modules/CancelTurns.lean), [Every binary assignment](modules/ColorTurns.lean), [Distinct visits](modules/MarkedTour.lean) |
| How much state is necessary? | [Period bound](modules/TurnBound.lean), [Exact minimum for every limit](modules/TurnReader.lean), [Fixed 24-letter case](modules/FixedWords.lean) |
| How do three zeros control the distance between optimizers? | [Supplied algebra](modules/SRGGap.lean), [Native operator, gap and sharp bound](modules/Merger.lean) |
| What does an ordered crossing list retain? | [Two-bit rule and minimum number of states](modules/CrossingWord.lean) |
| How are the two twelve-point sets selected? | [Comparison families](modules/TwoDials.lean), [No shared rim marks](modules/Rims.lean) |
| Which steps have equal rank and span? | [Small steps](modules/SmallSpan.lean), [All larger steps](modules/LargeSpan.lean), [Equivalence and ordering obstruction](modules/HeightSpan.lean) |
| How fast does the rank grow? | [Exact row count](modules/ExactRank.lean), [Upper bound and ratio limit](modules/LargeDecay.lean), [Lower bound](modules/LargeLower.lean) |
| Which lag maximizes the harmonic interaction? | [Phase](modules/Phase.lean) |
| Why 309, and which comparison fixes the scale? | [Bridge](modules/Bridge.lean), [Threshold](modules/Threshold.lean), [FourZeros](modules/FourZeros.lean), [Host](modules/Host.lean) |
| What do 441 and 900 share? | [Pairs](modules/SRGReopeningPairs.lean), [Family](modules/SRGReopeningFamily.lean), [Excess](modules/SRGReopeningExcess.lean) |
| Where do two optimal origins appear? | [Origins](modules/Origins.lean), [First update](modules/Four.lean), [Fold](modules/Fold.lean), [Shared point](modules/Common.lean) |
| When are the first visits? | [Launch](modules/VesicaFirst.lean), [Both faces](modules/WindowOther.lean), [Exception](modules/WindowExample.lean) |
| Can an observer exchange on the limiting cycle? | [Chords](modules/CycleChord.lean), [Stages](modules/CycleStages.lean), [Continuous choice](modules/CycleSelector.lean) |
| When does an exchange force a square? | [Parity](modules/Parity.lean), [Quarter turn](modules/Quarter.lean) |
| Are the eight and 24 directions necessary and sufficient? | [Relative axes](modules/Compass.lean), [Side identities](modules/Edges.lean), [Both polygons](modules/Realize.lean) |
| Which changes of clock are harmless? | [Term progress and determinant bound](modules/Progress.lean), [Comparison of paths](modules/Compare.lean) |
| Can autonomous fractional steps reproduce the map? | [Two equal prestages](modules/Collision.lean), [Isolated relative return](modules/NoFlow.lean) |

## Run the verification

Start at the repository root with Python 3.11, Git and elan available. On Windows use Command Prompt and your activated conda environment. The kernel pins Lean 4.37.0-rc2 and Mathlib. For a fresh checkout, prepare the kernel first.

~~~bat
conda activate torment
cd lean
lake exe cache get
lake build TriOctagon.ABCCorridor TriOctagon.ABCIdentityStage TriOctagon.Alternating TriOctagon.CriticalProjection TriOctagon.FlightTheorem TriOctagon.Magnetic TriOctagon.Native TriOctagon.SRGClosest TriOctagon.SRGFixedSummits TriOctagon.SRGLevelRank TriOctagon.SRGReopening TriOctagon.SRGTwoBands TriOctagon.StripLift TriOctagon.Symmetry
cd ..
python -B notebook/geometry/lean/verify.py --jobs 4
~~~

Reduce the job count for a machine with less memory. If the geometry folder is unpacked separately, pass the path to the prebuilt repository with the option --kernel PATH. Use the [baseline kernel](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/ee879ec9dbc5340970da043fd2c002f640454e80) if a later revision changes any of the pinned inputs.

The verifier checks the [kernel inputs](kernel.json) and [module digests](modules.json) after normalizing line endings, compiles in dependency order in a fresh temporary directory, treats warnings as errors and checks all local declarations for transitive axioms. Only propext, Classical.choice and Quot.sound are allowed. GeometryAudit then compares the named theorem count in each module with the declared total.

The newly enclosed relative returns and interpolated event times use [separate interval certificates](../exchange/REPLAY.md). In particular, the no-flow theorem is conditional on isolation and other stated hypotheses. The application to 3B uses those numerical enclosures.
