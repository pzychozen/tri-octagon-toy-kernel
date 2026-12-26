# NGI 07 · Sending an interval by the duration of contact

**The outer clock recovered the inner width from its own motion.** One inner face acted on one outer face through the 042 spring. The other two faces evolved freely. In 512 settled preparations the receiver read every 8-bit symbol, including with unknown angular start, both directions of spin and up to 10% mismatch in the sampling period. These trials test the channel. The parent study grades subsequent decisions.

There are two additions. The inner clock sets a temporary geometric scale from its own measured opening. The outer clock counts anomalies in its own velocity update. The native dynamics and the Lab are untouched. This is a controlled numerical link. The existing geometry does not autonomously choose a scale or create a detector.

## How the pulse works

**Sender.** Read the local three-power phase difference and take half its absolute principal angle, $0\le k\le\pi/2$. Round $k$ to the nearest of $2^b$ equally spaced levels including the endpoints. For index $j$ and positive integer spacing $a$, choose

$$
N=(2^b+1)a+1,\qquad C=(j+1)a,\qquad D=C/N.
$$

The 043 × 044 gate is open whenever an inner circular arc crosses the finite outer panel. Write the three existing analytic supports as $(s b_i(\theta)-2)/(4\sqrt{3})$. In the six-window regime their maximum rises on the first 30° and reflects over the next 30°. To open for fraction $D$ of a uniform 60° turn, set

$$
\theta_\mathrm{in}=30^\circ(1-D),\qquad
s=\frac{2}{\max_i b_i(\theta_\mathrm{in})}.
$$

The contact law continues to resize the rotating cube. The new control varies the relative inner scale $s$ between transmissions. All tested scales are closed at 0°, where a separate actuator could change scale. We charge no slew time or mechanical work. At fixed scale and speed, changing the stored width has **no effect** on the contact duration.

**Receiver.** At each tick retain only the previous outer position and velocity and compute the local residual

$$
E_t=v_{t+1}-0.8v_t-0.05z_{t+1}+0.30(h_t-h_*).
$$

The existing 042 spring gives $E_t=-0.1(h_t-h_*)\,p_A$ during contact and zero otherwise. Here $p_A$ is the sender's proximity. Counting $|E_t|>10^{-10}$ needs no knowledge of $p_A$, sender angle, scale or gate status. Exact contact is invisible whenever $h_t=h_*$ or the force is too small. The decoder assumes calibrated coefficients and precisely readable local fields. Other forces, sensor noise and missed ticks can mimic a pulse.

In clamped mode Z the spring-only route changes $h,v$ while the oscillator update does not use either variable. This explains why the receiver's complex coordinates agreed exactly with an equal-time freely evolving control. Coupling through gain can affect those coordinates. These conclusions are specific to this implementation.

### Two timing budgets

- **Framed count.** Observe $N$ uniformly spaced samples of one period, with sample offset 0.23 of a tick to avoid tangencies. Decode $j=C/a-1$ if integral and in range. At eight bits this costs 258 updates for unit spacing, or 515 with spacing two. The maximum half-width rounding error is 0.176471°. The second scheme flags a single count slip. The counter, old position, old velocity, current scale and sweep index are transient. The scale must remain available throughout transmission.
- **Measure the period as well.** Hold scale fixed and count from a rising edge to the fall and the next rise. Let $c$ be the open count, $p$ the measured period and $\tau$ the actual period in samples. Round $Nc/p$ to the nearest multiple of $a$. With an ideal noiseless rectangular window, both open and closed spans longer than one sample, $|p-\tau|<1$ and $|c-D\tau|\le1$. Thus $|Nc/p-ND|\le N(1+D)/(\tau-1)$. At eight bits with spacing five, $N=1286$ and $\tau\ge0.9N$, this is below 2.23 ticks, less than half the symbol spacing. The test held scale for 2,833 updates, allowing two periods at $\tau\le1.1N$ plus three ticks. The observer needs a previous open/closed bit and edge counters. This argument assumes constant speed, no missed edges and a resolved force. It gives no protection from independent within-period speed fluctuations.

## What passed and what failed

| Check | Result |
|---|---|
| Actual finite panels, 256 symbols × 258 ticks × three panels | 198,144 agreements with the analytic open mask. Every active arc had two finite cuts. Smallest in-panel margin 0.32254 |
| Four starting states per symbol, full 042 coupling | 1,024/1,024 correct with the velocity detector |
| Spring only | 1,024/1,024 correct |
| Gain only or blocked | 1,024 erasures each with this detector |
| Settled live clocks, framed and then unaligned | 512/512 correct on each leg. Largest normalized count error on the unaligned leg 0.922 tick or less |
| Independent random rotations of the two inner faces | 512/512 correctly transmitted the current symbol on each leg. Only 1/512 still matched the intended symbol |
| One count changed by ±1, all eight-bit symbols | Unit spacing silently substituted 510/512. Spacing two detected all 512 as erasures |
| Scale held at 0.84 | Same count of 15 for every symbol |
| Scale rounded to 0.01, 0.001, 0.0001 | 14, 132, 256 correct of 256 at the chosen sampling phase |
| Sampling exactly on tangent boundaries | 128/256 correct |
| Eased spin with uniform calibration | 0/256 correct. Inserting the existing easing function at the entry angle restored 256/256 |

The eight-bit uniform sweep needs scales from 0.82923 to 0.96041, with adjacent values as close as 0.00030145. The ordinary cube scale slider has a 0.01 step. Finer programmatic control is an explicit cost. The common inner rotation cancels from the local phase difference. A differential slip before encoding can produce a different but valid symbol. Pulse integrity alone cannot detect that semantic error.

## Reproduction

Use Node 24.24.0 from this directory and the original sibling checkouts.

```cmd
conda activate torment
node test.mjs
node contact.mjs
node real.mjs
node real.mjs ..\..\.. --slip
```

- [Timing results](timing.json) cover every 4-, 8- and 12-bit symbol at spacings 1–3. [Pulse](pulse.mjs) caches angle-grid geometry only. [Period estimator](duration.mjs) reads binary events.
- [Finite contact](contact.json) and [sample trace](trace.json) use the original 042 write routine and 043 × 044 finite-panel gate. Trace fields include ground truth for the external grader.
- [Live channel](spring.mjs) evolves all four faces in place. [Post-settle audit](real.json) used 128 warmup and 4,096 free updates before imposing the test angles. It compared each first transmission to the original routine and each second to an equal-time free receiver. All 512 source comparisons matched. The largest outer gain drift after the further 4,096 updates was below $3.34\times10^{-16}$. The [differential-slip control](slip.json) retains the first failure. These are prepared symbol tests, separate from ordinary supervised enrollment.

