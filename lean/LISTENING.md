# Pin clocks, pole parity and spring timing

[Return observer](TORUS_RETURN.md) · [Experiment catalog](../experiments/README.md) · [Theorem index](THEOREMS.md)

The three modules add **37 named results** for NGI 18–21. They formalize the signal model and the conditions under which its readings can be inverted. The experiments separately measure how often those conditions are met.

## Where did a return leave?

[EncounterPins](TriOctagon/EncounterPins.lean) uses the same ports, destination function and local pole operation as [ReturnTraffic](TriOctagon/ReturnTraffic.lean). Its ten results cover the following steps.

1. For any history of executed local reversals, `pole_from_count` gives the initial sign with the parity of reversals at that end applied. A ledger entry names the end that sent the incoming packet, so the affected end is its opposite. This count can include a rejected message. It cannot recover the contents.
2. The 82° windows on adjacent axes overlap on [38°, 82°] measured from the first axis. Under automatic Exchange reversal, the transition indicates whether the nearest gap and actual arrival coincide. `selected_pin` assumes this bit is observed and the candidate list contains the true arrival.
3. Encode A, B, C as 0, 1, 2. For the adopted winding of −1 and source sign p at launch, the arrival letter is j − p modulo 3. The inverse adds p at the opposite end. Use the sign **after** processing any encounter on the launch tick, 15 ticks before arrival in the replay. `recover_source` proves the inverse for every history through launch. `current_iff` gives the precise failure condition for substituting a different history. An odd difference in the source end's reversal count changes the answer.
4. `same_letters` checks two different departures leading to lower B after upper A. The [source experiment](../experiments/NGI_21_Spring/origin/README.md) supplies the two bearing histories. The Lean witness checks their routing arithmetic. A departure gap alone gives no sender identity.

## What does a comparison preserve?

[ObserverCue](TriOctagon/ObserverCue.lean) contains twelve results. With unit input energy and common power share C, the isolated graph at g = 2/3 has squared self-overlap (2C − 1)² after every odd number of steps and 1 after every even number. The odd score cannot distinguish C from 1 − C. At g = 0.6625 the supplied scalar forecast after 15 steps can cross the 0.99 threshold in either direction relative to this cue. `forecast_disagrees` verifies both rational examples. This does not verify nonlinear trajectory predictions.

For face sums a and b, rotations u and v multiply their cross product a·conj(b) by u·conj(v). A common unit turn cancels. Opposed quarter turns negate the product. A prepared conjugate companion gives a², so a and −a are indistinguishable. Interpreting the product's argument as a measured phase requires nonzero face sums.

## How does a spring transmit a clock label?

[SpringClock](TriOctagon/SpringClock.lean) contains fifteen results. With known local drive, the velocity residual equals −0.10 times receiver displacement times the enabled gain. Zero displacement can hide a contact. If each of the three measured coordinates has absolute error at most e, the residual error is at most 2.1e. This deterministic bound is conditional on bounded errors. A Gaussian standard deviation alone cannot guarantee it.

Under the [duration experiment's](../experiments/NGI_21_Spring/duration/README.md) ideal mask, label j produces high samples from 17 − j through 18 + j. A clean read gives 2(j + 1) samples. The falling edge and this count recover the offset plus the one-way delay modulo 15. `delay_ambiguity` shows how one extra tick can mimic an extra slot. The mask itself is checked numerically against the panel model.

For the reply, two equal delays can be inferred by halving their sum. With each leg in 0–14 ticks and an even sum, `split_correct_iff` proves that the half-sum correction works exactly when the legs are equal. From the sum alone the admissible split is unique only at 0 and 28. With no resizing, the coincidence of a zero reading and an even lower opening occurs once in any 30 consecutive ticks. This marker still requires deliberate transmission and a calibrated delay.

The proofs assume the specified observation and transmission rules. They do not certify floating-point replay counts, autonomous selection of a protocol, or any new dynamics in the native kernel. The original atlas claim classifications are unchanged.
