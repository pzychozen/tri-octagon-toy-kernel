# NGI 07 · A missed lesson boundary

**Correct feedback can still write the wrong constraint.** We swapped presentations two and three and left the enrollment schedule unchanged. Both clocks kept running. The teacher computed the correct bit for each newly presented vector at its actual position. The learner got the vector, one bit and the scheduled step.

We tested the NGI 06 original and NGI 06 fresh banks. The latter uses seed 7,411,406, distinct from GPT's independent new bank. Each bank has 512 distinct enrollments, repeated for the two requests to reverse X or Y. The controller used the reviewed uncapped NGI 07 standard branch. Fresh clocks settled for 128 ticks. Each presentation took one tick, with 4,096 additional ticks after each pair. Every completed enrollment underwent a one-tick plan and a 4,096-tick hold after acceptance or refusal.

| Result per 1,024 requests | Original, ordered | Original, shifted | Fresh, ordered | Fresh, shifted |
|---|---:|---:|---:|---:|
| Empty intersection at lesson 3 | 0 | 296 | 0 | 292 |
| Completed enrollment | 1,024 | 728 | 1,024 | 732 |
| Already wrong among completed | 0 | 112 | 0 | 128 |
| Edits accepted | 512 | 256 | 512 | 252 |
| Edits declined after enrollment | 512 | 472 | 512 | 480 |
| Accepted from all-correct histories | 512 | 200 | 512 | 198 |
| Previously correct histories losing a protected sign | 0 | 50 | 0 | 44 |
| Strict successes | 512 | 150 | 512 | 154 |

Success requires a correct enrollment, acceptance, primary gain error below $10^{-9}$ and correct signs at positive unit and both additional signed magnitudes. Scoring never gates an edit. The pilot throws an assertion for empty intersections. We recorded those as rejected enrollments. [Raw observations](boundary.json) include the first damaging edit on each bank.

## A cheap preventive check

Require the first two vectors to occupy X and Y in either order. Each line counts either sign. The online version checks the first vector and holds one temporary bit for which line it occupied until the second arrives. Membership uses the absolute determinant with a unit axis divided by the vector length, below $10^{-10}$. Both banks had 1,024 alarms on 1,024 shifted requests and zero on ordered requests. The check ran alongside the unmodified learner for diagnosis. Rejecting those shifts would prevent the losses at the cost of discarding those enrollments.

When X′ was exactly Y with identical signed magnitude and label, swapping them produced the same sequence of inputs and feedback. Even both final phase readings matched exactly. Direction alone cannot distinguish those roles. A guard would need an enrollment marker or another source of information. The detector also presumes exact primary axes.

## Two angular limits

At the third presentation the first later constraint spans a semicircle. The inner readout landed on the negative side of the ±π cut in 176 original and 256 fresh ordered requests. Taking the absolute principal angle before halving it recovered the half-width to within $4.45\times10^{-16}$ radians. Maximum recovered center error stayed below $3.56\times10^{-15}$ radians across ordered and completed shifted histories. An accurate reading alone cannot validate the assignment of a lesson.

For a separate all-positive trial, A was (−90°, −30°) and B was (−30.003°, 89.997°). Their overlap was 0.003°. A differential +0.002° outer turn moved the bearing from −30.001° to −29.999°. The primary Y sign reversed. The inferred B center jumped from 29.997° to −89.998° after 4,096 ticks. The usual linear sensitivity formula only applies inside a fixed primary sector.

Run `node boundary.mjs` from this folder after `node reproduce.mjs`. All timing and results concern the isolated simulated receiver.
