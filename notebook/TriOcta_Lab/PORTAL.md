# Portal geometry in TriOcta Lab

[Lab home](README.md) · [Research 042](../042_Portal_Geometry/README.md) · [Timing and regeneration](../042_Portal_Geometry/TIMING_AND_REGENERATION.md) · [Validation](VALIDATION.md#portal-geometry)

Open **Observations → Portal geometry**. These local tools simulate the March 2026 historical engine in a browser worker. A and B have independent complex triads, shell velocities and memory. In Observatory, the two folded sizes continue to use one shared state. Nothing from this workspace writes to TORMENT, to a running experiment or to the run library.

Use the display selector above the diagram and the metric selector above the trace independently. Click a chart, scrub, play or type a tick number. Select menus apply immediately. Apply edited numbers with the large run button. Methods lists the premises of the active tool. Exports contain the applied settings, measurements and detail tables. Opening a local address with the indicated fragment selects a tool directly.

## Portal pair · #portal

![Twin dials and shell trace](PortalPair.png)

The default starts with the original conjugate pair after 500 burn-in steps. The hands show the complex bearings, the three light points show individual oscillator angles and the two rim markers track the 12-position counter. Both counters advance together. The center shows the thresholded label and the product of the two gate proximities. Shell height is marked below the dials. The center score weights the two norms by cancellation and proximity.

Try **Both links off**, then **Try sign reversal**. The second example starts directly from (1, i, 1) and its conjugate. Step through ticks 0–3 to see two signs change together. Switch to Signed product to see the complete trace. The intrinsic cross product and the historical signed product J are separate readouts.

## Stability map · #stability

[Map preview](PortalMap.png). Choose the vertical axis to view the three original slices. The selected cell opens in Portal pair at the last tick sampled by the historical classifier. The scanner samples before the update, whereas playback also includes the terminal post-update frame. This accounts for the one-tick offset between the scanner's last window and the pair’s late summary.

Rings identify the seven settings present in every slice. The 105 slots use 91 distinct evaluations. The data export keeps all three copies of each shared setting. The map marks nearly constant J readings with an asterisk. Next escape and Next fallback locate exceptions. An escape means the pair missed the scanner's occupancy criterion and can include a bounded offset.

## Phase probe · #phase-probe

[Rotation](PortalPhase.png) · [Reflection](PortalMirror.png). Change A at the end of a 3,000-tick settling period. Compare rotation, scaling, conjugation, reflection and a half-turn. The comparison always includes the same unmodified pair. Select Blocked to withhold both changes from B. Select Proximity only or Density only to isolate a donor statistic, or send the changed proximity through gain or spring separately. The inputs displayed at tick n act on the receiver at tick n + 1.

The first response button moves to the first above-threshold vector or shell change. The test memory shortcut opens the separate signed-turn experiment. It uses the magnitude of the present rotation when supported and otherwise starts with 0.025 rad. It never carries a modified receiver into the controlled study.

## After disconnection · #after-link

[Reference comparison](PortalMemory.png) · [Signal decay](PortalDecay.png). In the 96-case protocol both inputs are removed. In the 128-case protocol the incoming values after writing come from an unturned control. Blocked and Foreign change the input during writing. Foreign balances each unrelated tape sign against each assigned direction and doubles the case count.

Lag zero is the cut. The frozen reference uses a stored scalar. The free copy starts from a saved receiver state and advances alone for the elapsed lag. The twin has undergone the same write and release schedule without a turn. The sign of the memory difference predicts the direction of the turn, with a dead band at the chosen threshold. The norm, shell and log-ratio alternatives use the opposite sign at writing and keep that rule through later reversals. The origin score uses the closest prepared receiver bearing. The trial export follows the selected lag.

### Clock alignment · #clock-test

[Median error](PortalClock.png) · [Maximum error](PortalClockMax.png). The first investigation compares four successive write durations with four saved ages. For a write of W ticks and an age of k ticks, the forcing phases match when W + k is divisible by four. The prediction uses no turn data. The no-turn twin grades reference error. Click a cell to inspect its minimum-error count, numerical ties and signed-turn scores. The live model and Python can differ by roundoff in the aligned cells.

### Memory reset · #reset-test

[Recovery counts](PortalReset.png) · [Signed medians](PortalSigned.png). The second investigation keeps the local spring and removes both incoming terms. A reset restores the unturned twin’s current memory. Compare intact, one-time, repeated pre-update replacement, and joint one-time restoration of memory and the complex oscillators. The shell is retained in every case. Lag zero follows the substitution. The readout is taken after each free update, before the next replacement.

The upper plot can switch from sign counts to signed medians or median magnitude. The two magnitude displays use a symmetric inverse hyperbolic sine scale relative to the threshold. The trace below uses linear units. A fixed threshold is an analysis choice. A recovered sign from surviving oscillator differences does not demonstrate recall from a fully erased state.

## Carrier study

[Carrier map](PortalCarriers.png) · [Memory range](PortalRange.png) · [Ratio at the cut](PortalRatio.png) · [Study notebook](../042_Portal_Geometry/carrier_study/README.md)

Open **Observations → Portal geometry → Carrier study**, or append **#carrier-study** to the lab address. Both studies default to the original and fresh grids together. Each grid uses 48 preparations with two turn directions. The reference experiment uses ±0.025 rad, 64 connected ticks after the turn and 256 free updates. Changing the write duration or turn angle makes a new experiment. The worker reruns the historical equations locally.

1. Pick a row and column in the map. B keeps the selected factors. All other factors, memory, shell, counter and velocity come from its own unturned twin. The number is the median of the memory contrast multiplied by the assigned sign. Mint cells contain same-sign readings, orange opposite-sign readings, blue both and grey unresolved readings. The selected cell has a white outline.
2. Compare **Norm** and **Ratios** at tick 23. Switch the memory threshold from 10⁻⁹ to **10⁻¹⁴ · exploratory**. The smaller response has the opposite sign. The threshold affects counts, while memory and timing keep their original values. **Memory range** shows all signed observations from minimum to maximum.
3. Choose **Ratio at the cut**. The horizontal axis shows the change in ln(r₂/r₀) from the intact B before A turned. Dot stacks separate nearby measurements visually. Both ratio checks use a fixed 10⁻⁹ threshold and the reversed sign rule. They describe the intact receiver at disconnection regardless of the selected mask and cursor.

The 16 masks combine total norm (1), relative magnitudes (2), channel-0 phase (4) and relative phases (8). Add the selected values. Mask 10 retains normalized geometry with the common phase restored from the twin. Mask 14 also keeps the common phase. Mask 16 tests relative magnitudes with unit norm on each side at disconnection. Mask 17 removes a pure scale transplant as a null control. These last two controls are in the selector outside the map. The trace export includes every mask's signed median. The detail export keeps the raw differences B minus twin for each trial at the cursor.

## Channel swap

[Peak timing](PortalSwap.png) · [Signed memory](PortalSwapMemory.png) · [Peak counts](PortalVotes.png) · [Trial-level audit](../042_Portal_Geometry/channel_swap/README.md#does-the-swap-move-the-peak)

Choose **Channel swap** or append **#channel-swap**. Moving between the studies preserves applied grid, angle, duration, threshold and lag. The swap always starts from relative magnitudes alone (mask 2). Both branches use the same sign labels. One branch exchanges complete values 0 and 2 once in B and in its twin. Each branch subtracts its own twin. The raw twin shift is a separate measurement.

**Peak timing** expands the neighborhood of the three maxima. Each lane uses the absolute value of its turn-signed median divided by its own peak. Select a tick or jump to a peak. The lower chart always shows the full time range. Gain is the median of per-trial swapped/original memory quotients with zero denominators excluded. Gap is the difference between the two contrasts within a trial. The stronger count checks a strict increase in magnitude with the same nonzero sign over all post-cut samples.

**Peak counts** counts each trial at every tied maximum. The sidebar reports unique winners at the median trace's peak, total ties and the smallest advantage over the runner-up. The detail CSV retains all peak ticks per trial, separated by a vertical bar on ties. It also includes the raw twin shift and both ways to calculate memory at the selected tick.

**Paired update** evolves the memory difference using the difference in bounded J at each step. For same-sign products j and k it uses (j − k) / ((1 + |j|)(1 + |k|)). **Direct subtraction** subtracts stored memories as in the original CSV experiment. Subtracting two nearly equal values can obscure the smallest margins. Carrier study uses direct subtraction. Browser rounding can change tied peaks and the endpoints of the exploratory threshold window. The notebook checks the peaks separately at 50-digit precision from the recorded cuts.

## Sources and scope

[Original equations and checks](../042_Portal_Geometry/checks.md) · [Browser model](web/portal-math.js) · [Tests](tests/portal_checks.mjs). The simulations are deterministic. The historical oscillator step, alignment convention and four-step forcing period apply here. No mapping from this pair into the two displayed sizes or native memory architecture is assumed.
