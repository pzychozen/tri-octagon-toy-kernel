# When to ask again

These modules state which assumptions the clock needs before interpreting a silence or a reply. The experimental scores and noise tests live in the [experiment directory](../experiments/README.md). The proofs check the mathematics of the observers. They make no assertion about autonomous implementation inside the native oscillator.

| Source | What it checks |
|---|---|
| [PinLogic](TriOctagon/PinLogic.lean) | Three possible flight delays, monotone exclusion, a changing-delay counterexample and pin coordinates |
| [SignedPins](TriOctagon/SignedPins.lean) | Encoding the three exclusion marks and a sign, and the persistence of opposite signs under a common record |
| [TwoClocks](TriOctagon/TwoClocks.lean) | Forecast coordinates, revision decomposition and opposite decisions from the same record |
| [HoldSignal](TriOctagon/HoldSignal.lean) | Equal spring residuals, conditional slot decoding, randomized value and regret for two given populations |
| [InnerSurvey](TriOctagon/InnerSurvey.lean) | Which letter is impossible for the ordinary launch, why unknown polarity invalidates the test, and the role of a calibrated score |

For [NGI 27](../experiments/NGI_27/README.md), the population values depend on the simulated payoffs. A trusted one-bit report is an added observable. For [NGI 28](../experiments/NGI_28/README.md), the learner is supplied candidate predictions. The regret inequality requires a uniform error bound that the fit has not established. The transfer proof concerns one ordinary synchronized donor, not arbitrary playback.

The [flow repository](https://github.com/pzychozen/navier-stokes-three-pins/blob/92d29b6/PROOFS.md) separately covers rational shifts, sampled trajectories and crossed-frame geometry. Reproduce this repository’s audit with `python verify.py` in the lean directory.
