# What a missed contact can leave behind

[NGI 22 replay and report](../experiments/NGI_22_Recovery/README.md) · [Pin clocks](LISTENING.md) · [Theorem index](THEOREMS.md)

The two modules add **22 named results** for the Exchange observer. They study what follows from a correctly registered observation. The replay separately measures how often each observation is available.

## When the same lower pin hears a return

[Recovery](TriOctagon/Recovery.lean) reuses the pin routing and meeting law. Number A, B and C as 0, 1 and 2 modulo three. A positive sign means +1 and a negative sign means −1.

1. Lower pin b departs at tick s with sign l after any local reversal. Its target is a = b − l.
2. At s + 15, upper pin j starts with sign q. It reverses exactly when j = a. It departs with the resulting sign p.
3. The lower end hears d = j − p at s + 30.

**If b = d then l = q.** The theorem `same_pin` compares the lower sign after the first encounter with the upper sign *before* the second. It assumes both flights exist. It needs neither the upper departure letter nor an absolute sign reading.

For example, B with positive sign targets A. With a positive upper starting sign, A can reverse and send to B, or C can hold and send to B. The same lower letters establish equality of signs while leaving the upper reversal unresolved. `same_pin_ambiguous` supplies both alternatives for every b and l.

With b and l known, `ambiguous_iff_target` gives the full criterion for both upper starting signs to remain possible before other observations. It happens exactly when d = a. In that case a reversal is impossible by `hit_cannot_echo_target`.

## Recovering a missing bit

Given j and d, `read_sign` recovers the unique sign p. Between two recovered signs, one unknown reversal opportunity can be identified by their difference. With two opportunities and the second observed, undo its effect first. `one_missing` proves this even when both endpoint signs agree. With two unknown opportunities, complementing both bits preserves the endpoint by `two_missing`. Further evidence is needed to distinguish the histories.

Under strict alternation, the next fifteen ticks contain seven more opportunities on the same side. Shifting a 15-tick flight by one tick changes the assigned end. The proofs assume the registration when comparing signs.

## Why a packet can rule out a pin

[RecoveryCone](TriOctagon/RecoveryCone.lean) uses the [mirror readout](../experiments/NGI_22_Recovery/mirror/README.md). Common unit rotation preserves each signed channel area. Conjugation reverses it.

For a positive unknown ray coefficient r, put u = r/(1+r). Then

    (1−u)c + um = (c + rm)/(1+r).

Each scalar half-space test therefore keeps its sign. The same u and offset must satisfy height and all three horizontal score comparisons. `retained` proves that a valid launch survives if its true offset survives calibration. `singleton_sound` then recovers both the pin and its post-contact sign if precisely one candidate remains. `endpoint_only` shows why including u = 0 can admit a candidate that fails for every positive r.

These are conditional, exact-arithmetic results. Calibration, floating-point tolerances, the complete history search and its empirical success rates remain separate checks. The observer reads existing packets and leaves the kernel unchanged.
