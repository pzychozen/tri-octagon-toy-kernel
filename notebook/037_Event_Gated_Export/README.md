# 037 · What survives an event-gated reset?

[Notebook](../START_HERE.md) · [Paper by Hilmir Frímann Halldórsson and ChatGPT 5.2, 30 January 2026](Event-Gated%20Export%20of%20Recursive%20Geometry%20into%20Nonlinear-2.pdf) · [Source checks and equations](checks.md) · [Previous review](../036_Temporal_Ordering/README.md)

Reviewed 24 December 2026. The paper asks whether an internal geometric transition can give another system a direction without receiving anything back. The January code computes a complete internal history, then uses it to steer three external bodies. Their velocities are explicitly reset. Their subsequent motion gives us a way to measure what those resets transmit.

**The most useful distinction is between recognizing the orientation and preserving the three individual directions.** I added two measurements on the archived velocities. At 329 of 371 resets under gravity, the three recorded planar headings together identified the intended triangular orientation. Only 73 of those 371 resets placed all three headings within 10° of three distinct target directions, even allowing the body labels to swap.

![Four triangular orientations and two measured responses to the same orientation](triangles.png)

## Two pairs of opposite triangles

Let q be the twelve-step corridor index. [Equations 2 and 5](Event-Gated%20Export%20of%20Recursive%20Geometry%20into%20Nonlinear-2.pdf#page=7) assign the three velocities the angles 30°q, 30°q + 120° and 30°q + 240°. Draw them as points on a circle.

- Advancing q by one turns the triangle 30°.
- Advancing q by two inverts the set of three directions. Overlay the two sets and there are six rays.
- Advancing q by four recovers the same triangle with cyclically permuted body labels.

That gives two opposing pairs, one at q = 0 and 2, the other at q = 1 and 3. The second pair is rotated 30° from the first. This is the same **planar relationship** we saw in the [dual-tetrahedron projection](../029_Dual_Tetra_Color/README.md). The data specify velocity directions. They leave open any assignment to three-dimensional shell vertices, faces or gaps.

A simple way to read the four orientations is to triple each measured heading φ and average the resulting unit arrows.

**H₃ = (exp(3iφ₀) + exp(3iφ₁) + exp(3iφ₂)) / 3.**

At a perfect reset the three arrows coincide after tripling. Their common value is iᵠ. A half-turn of the triangle reverses H₃. The sixth harmonic would give (−1)ᵠ and merge each opposing pair. H₃ retains precisely the distinction the fixed six-ray distance cannot report.

These are **new checks on one archived seed**. The orientation is read from the recorded velocities alone. q is used afterward to grade the answer. The score is measured after the external integration and wall check on the reset step. It does not measure long-term memory. A weak or distorted triangle can still yield the right nearest orientation. Compare steps 402 and 770 above. [Individual measurements under gravity](triangle_gravity.csv) · [Free run](triangle_free.csv)

## Why the six-ray result looked different

At q = 1 the commanded angles are 30°, 150° and 270°. Each is exactly 30° from its nearest fixed 60° ray. All three perfectly transmitted directions therefore fail the paper’s 10° alignment test. At q = 2 all three pass.

![Fixed rays versus each body's own target, followed by the last reset and the box failure](probe.png)

Among the 1,113 body observations recorded on the 371 reset steps with gravity active, 387 lay within 10° of a fixed ray and 659 lay within 10° of their own assigned planar heading. The first count reproduces the paper’s 34.8%. The second asks how faithfully the individual direction was received. In three dimensions, including vertical deflection, 389 were within 10° of their assigned vector. [Target comparison](targets.csv) · [Shifted direction checks](offsets.csv)

## What the clock was doing

Both saved internal histories are byte-identical. The two external runs also agree through step 399. The gate tests a stage change or a turn of total Z greater than 15°. The code adds a requirement for that turn test. Both adjacent norms must reach 10⁻¹⁰.

| Recorded steps | External history in the gravity experiment |
| --- | --- |
| 1–399 | Reset on every step, gravity off |
| 400–770 | Reset on every step, gravity on |
| 771–772 | Gravity continues without resets. All bodies still in the box |
| 773–59,999 | No more resets. Two bodies outside the specified box on every saved step |

The stage changes only at 1, 4, 7 and 10. The turn test passes at every step from 2 through 770. Then the shrinking Z envelope closes the test. The sector index continues to advance. This extends the lesson from [settling order](../036_Temporal_Ordering/README.md). An observation can go quiet while another part of the model keeps moving.

The gravity-free total of 99.36% follows from the alternating even and odd resets, then a long coast after the final even reset. In the gravity run the wall routine reflects each component at most once per step. At step 773 one proposed coordinate of 3.5555 becomes −1.5555 and is still outside. That is also the step of the largest velocity change. All 371 gravity-on resets precede this failure. The record supports a one-step response comparison. It cannot establish repeated recovery between separated events in a closed box. [Transition record](transition.csv) · [Counts](groups.csv)

## What I would bring into the clock

I would add a **Three-body probe** under Observations. I would keep the two historical recordings available exactly as saved and distinguish them from any new experiment.

1. **Gate timeline.** Show stage, Z turn, both norms and the reason for each reset or unavailable angle. Link the cursor to the earlier component view.
2. **Triangle compass.** Draw the assigned and received headings together. Switch between individual body labels, opposing triangles, the original six rays and the full twelve. Show H₃ and the three-way matching error side by side.
3. **Paired replay.** Scrub the free and gravity runs together. Jump straight to gravity onset, last reset or first boundary failure. Flag escaped states and keep the historical coordinates available.
4. **Response checks.** Compare immediate response with later free evolution. Show how many eligible observations exist at each lag. For new runs, separate the historical wall rule from a repeated-reflection version and test time-step sensitivity before drawing conclusions about gravity.

The external experiment would only read a saved state. The January scripts use corridor index, stage and Z. They do not test a separate RSB spectral-branch condition. No application, kernel, archived output or accepted reference file was changed in this review.
