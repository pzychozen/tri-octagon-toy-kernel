# The carried sign on the recorded SIM01 run

[Model equations](EARLY_MOTION.md) · [SwitchTape.lean](TriOctagon/SwitchTape.lean) · [SIM01 report](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/SIM01_SURVIVING_RECURSIVE_MOTION/publication/v0.1/SIM01_REPORT.md#L23)

For the source reconstruction, the frame sets the argument of the drive. Engine A passes step/20 and B and C pass frame/10. The frame does not overwrite velocity or select a new center arrangement. The wrapped displacement differs from the carried increment by a box multiple. Fixed vertex offsets preserve all edge vectors. Engine C also reads the old bit before writing its sign.

**What if only the sign differs?** Fix a frame, velocities and the eight draws. Even allowing the two position arrays to differ, a mismatch at a given label persists through the next bit update (`sign_matters`). This follows because the gains agree and both bits therefore undergo the same permutation. It does not imply that future gains remain matched.

## Check of the saved switch decisions

The source freezes one gain per sweep and draws in center order when eligible. The 200 stored gains and 1,600 draws are exact integers in units of \(2^{-53}\). All gains strictly exceed half. On this tape, the real switch predicate is equivalent to the integer test \(100d < 2^{53}\). Each center consumes one draw per sweep.

Starting with all signs off, Lean computes **every successive bit** and verifies equality with the 201 stored states for each of eight labels. Toggle counts in source order are 2, 1, 2, 2, 1, 3, 2 and 1, for a total of 14. The output bits are exactly the inherited first block of [the repeated-drive experiment](PULSES.md).

Run `lake build TriOctagon.SwitchTape`. The optional `python check_sim01.py PATH_TO_SIM01_PUBLICATION_V0.1` and `python check_sim02.py PATH_TO_SIM02_PUBLICATION_V0.1` compare the two embedded data blocks against the hash-checked archives using NumPy. The SIM01 C file and its SIM02 inherited copy have the same bytes.

The claim concerns mathematical state and update order with the recorded inputs. The stored gains and random draws are experimental premises. Generating the random stream, executing the historical GUI and reproducing every binary64 position and velocity are outside the result.
