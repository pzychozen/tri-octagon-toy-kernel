# What sets the length of an opening?

[NGI 08 report](README.md) · [Interactive readings](Return_trip.html) · [Speed experiment](spin.mjs) · [Phase sweep](spin-grid.json) · [Echo trials](return-grid.json)

The two questions suggest two distinct experiments. In the first, speed changes the time the existing geometric gate is physically open in the simulation. In the second, a phase comparison selects the part of a fixed contact that conducts. Only the second includes an echoed response here.

## 1. Let the inner phase change the speed

Fix the scale at $s_*=(1+\sqrt3)/3$. The [contact calculation](natural/README.md) gives $15°<\theta<45°$ in every 60° sector. Put $q=6\theta$ in radians. Contact spans $\pi/2<q<3\pi/2$. An ordinary constant-speed sweep spends exactly half of its time in this interval, independent of memory.

Let $R,I$ be the two local components recovered from the current inner panel powers. Normalize them to $(a,b)=(\cos w,\sin w)$, where $w$ is the signed face gap. The sender never needs to evaluate $w$. Sample these components once at the start of a sweep. Introduce one new rule for the time spent traversing each angle,

$$
\frac{dt}{dq}=\frac{T}{2\pi}\big[1+\eta(a\cos q-b\sin q)\big],\qquad 0<\eta<1.
$$

This is positive and integrates to $T$ over a sector. I chose $\eta=0.75$. With $T=150$ updates the average speed is 0.4° per update and the instantaneous speed ranges from about 0.229° to 1.6°. The imposed motion is kinematic. There is no motor, effort model or native feedback law in this experiment.

[The simulation](spin.mjs) inverts the integrated law at each sample using 43 bisections, evaluates the existing support function at that angle and lets the spring conduct on **every** contact. No target duration is passed to the actuator. The two sampled components are transient controller values. They are discarded after the sweep.

$$
\frac{2\pi t(q)}{T}=q+\eta\,[a\sin q+b(\cos q-1)].
$$

Substituting the two edges gives

$$
\boxed{\frac{t_2-t_1}{T}=\frac12-\frac{\eta}{\pi}\cos w},\qquad
\boxed{\frac{t_2+t_1}{T}=1-\frac{\eta}{\pi}\sin w}.
$$

The **length** gives the magnitude of the separation. The **position** of the pulse distinguishes the two mirror senses. At 30°, 90° and 150° the receiver counted 44, 75 and 106 updates in contact.

The receiver reads only its spring residual. For known start and period, estimate $t_1,t_2$ by the boundaries of the observed run of active midpoint samples. Each edge is within half an update. For edge errors $u,v$, the squared norm of the sum and difference is $2(u^2+v^2)\le1$. The inferred unit vector is therefore within $e=\pi/(\eta T)$ of the true one. A conservative angular error for $k=|w|/2$ is $\arcsin(e)/2$. The listener rejects a radius inconsistent with this bound or an unresolved sign.

### What broke

[Live sweep](spin-grid.mjs) over both senses at 1° through 179°. A wrong reading has either the wrong sense or an error beyond the reported bound.

| Conditions | Within bound | Declined | Wrong |
|---|---:|---:|---:|
| Aligned, 150 samples | 354 | 4 | 0 |
| Aligned, 510 samples | 358 | 0 | 0 |
| Start one update late | 4 | 234 | 120 |
| Period −5% | 0 | 328 | 30 |
| Period +5% | 0 | 329 | 29 |
| Spring blocked | 0 | 358 | 0 |

At the coarse resolution the measured contact ranged from 39 to 111 ticks. The constant-speed control gave 74 every time. Both boundary samples fall exactly at tangency in this grid and are excluded. The first control assertion expected 75. It was replaced with a test of independence from the phase after checking the strict boundary convention. The [shutter study](natural/README.md) starts its sampling grid at a different angle and sees 75. Both continuous apertures cover half a sweep.

## 2. Use all three panel directions as a time reference

Apply the same speed rule over three consecutive sectors using in turn the local panel directions $\alpha_j=0,2\pi/3,4\pi/3$. No second spring is needed. If $T$ and $w$ stay constant over these sectors, the three durations obey

$$
D_j=\frac T2-\frac{T\eta}{\pi}\cos(w-\alpha_j).
$$

The three unit vectors sum to zero. The mean gives the period and the first harmonic gives the phase,

$$
\boxed{T=\tfrac23(D_0+D_1+D_2)},\qquad
\boxed{-\sum_j D_j e^{i\alpha_j}=\frac{3T\eta}{2\pi}e^{iw}}.
$$

This is the same 120° operation used to recover a local phase from panel powers. Here its input is three **durations**. A common change in speed multiplies the three durations by the same positive factor. It cancels from the angle. Mirroring the gap interchanges the last two ideal durations.

Each pulse length is accurate to one sample under ideal event detection. The inferred period can be off by at most two samples. The norm of the harmonic error is at most two, since a linear combination of three 120° unit vectors with coefficients in $[-1,1]$ has its maximum norm at a vertex of the coefficient cube, where the sum is zero or twice a unit vector. The listener uses the measured period minus two as a lower bound and rejects unresolved signs or inconsistent radii.

A 480-update record includes three nominal 150-update sectors and time for offsets. The simulated rotor waits at a closed position outside the burst. The receiver sees three complete pulses in order. This assumes a burst boundary and a known first panel. Additional switching, settling and acceleration costs remain open.

| Three sectors, same signed grid | Within bound | Declined | Wrong |
|---|---:|---:|---:|
| Nominal period | 346 | 12 | 0 |
| Period −5%, five ticks late | 348 | 10 | 0 |
| Period +5%, five ticks late | 350 | 8 | 0 |
| One panel out of order | 0 | 14 | 344 |
| Period changes from −5% to +5% | 0 | 228 | 130 |

A cyclic relabelling preserves the sum and rotates the recovered phase by 120°. The receiver cannot tell those cases apart from the three durations alone. This is a specific ambiguity even with exact measurements.

In the learned-history experiment, a uniform draw $z$ on $[-1,1]$ set period $150(1+0.05z)$ and delay $5+1.5z$. These two variations are correlated. The listener read all 2,048 widths within its bound. In [the stage table](by-stage.csv), turnThree made 839 guarded edits and all 839 signed repairs and undos succeeded. turnOrder made 110 bad writes, 100 of which lost a nominal sign. turnLate and turnDrift illustrate the risk of judging the link only by its writes. All 248 and 930 returned widths respectively lay outside their claimed bands despite zero failed writes. These last two arms deliberately violate the timing premises.

## 3. Return what the other clock heard

[The literal return](natural/README.md) uses fixed-speed contact and a phase-sensitive conduction condition. In a 50-update sweep there are 25 contact samples. Let $c=1,\ldots,24$ be the measured count and $\sigma$ its edge sign. Use the next contact to return that count and edge. The inner clock compares it with a fresh reading of the current inner state. It grants permission using the third contact. A partial reply or silence grants nothing.

One error on each leg can cancel. There is a cheap improvement. Keep the edge and change only the return pulse length. For $L=25$ contact samples put $M=L-1=24$ and send

$$
E_\sigma(c)=1+\left[5(c-1)+\mathbf1_{\sigma<0}\frac M2\right]\bmod M,
$$

where the remainder applies to the bracket alone. The inner clock expects the same transformation of its own count. The [new convention](natural/echo.mjs) is software. The numerical choice uses $5^2=1\bmod24$, so each sign has its own self-inverse permutation. The two directions differ by 12 counts. The wider versions with $L=75,255$ use the same formula and a direct expected-reply comparison. They require no self-inverse property.

A one-count error changes the expected response by five places around the cycle. If both sense readings flip, the offset changes by half a cycle. Even combined with a one-count forward error, the resulting distance is at least $M/2-5\ge7$. A single sense flip fails the edge test. Thus one count of forward error and up to four of reverse error cannot approve an incorrect interior message on these grids. An invalid count is refused. This assumes the correct contact index, a resolved and stable sender, the specified count and edge fault model, and an intact grant.

| 48 signed messages × 4 spin combinations × 9 count-error pairs | Correct grants | Refusals | Wrong grants |
|---|---:|---:|---:|
| Repeat the pulse literally | 48 | 1,448 | 232 |
| Use the distinct length convention | 48 | 1,680 | 0 |

These [1,728 live trials per rule](return-grid.mjs) detect errors by withholding permission. They do not correct a corrupted message. Exhaustive integer tests at 25, 75 and 255 contact samples also found no incorrect grants with up to four counts of return error. At five counts the short grid had 74 incorrect grants in 6,336 combinations. For example, negative count 1 should return 13. If the outer clock hears 2 it sends 18, and a −5 error restores the expected 13.

Across both learned-history banks the literal +1/−1 case granted every request and 80 written results lost their 5° safety margin. The distinct reply held all 2,048. With +1/−5 the distinct reply gave 1,272 incorrect permissions, 514 writes and 54 lost margins. Nominal signs survived those 54. An accurate echo can still validate an incorrect stored memory.

The speed experiment, fixed-speed echo and six-window scale code are separate mechanisms. No experiment here assumes their combined advantages.
