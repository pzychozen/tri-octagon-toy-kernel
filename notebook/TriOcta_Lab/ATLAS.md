# Math atlas · Research 045

Open **Math atlas** in TriOcta Lab, or append **#atlas** to the address shown by [Start Lab](Start%20Lab.cmd). All 14 instruments take independent inputs. There is no dependency on the active seed, timeline or run library. A fresh experiment does not need a live simulation. [Research overview](../045_Science_Atlas/README.md) · [Preview](../045_Science_Atlas/Atlas.png)

**Compare presets** restores the full parameter set for that case. Reset restores the instrument's initial values. Switching instruments keeps your most recent settings for the current page session. Hover a plot to inspect the nearest sample. On smaller screens, use the instrument selector above the title. **Plots CSV** includes series, units, parameters and revision. **Export JSON** includes the numerical payload, inputs, source records, plots and qualifications. Browser download preferences determine the destination.

## Geometry

Drag to orbit and scroll to zoom. **Orbit** rotates the camera. **Sweep** in the crystal view varies the offset between its allowed endpoints for visual comparison only. Hold the sweep before exporting a particular state. Neither action advances a kernel clock.

| Instrument | Start with | Read alongside |
|---|---|---|
| Twisted hex crystal | **Cube turn**, **Top**, then **Reset view**. The two hands' lower tips align with six projected corners. Use **Fixed gap** and **Sweep** to separate changing radii from their invariant squared difference. | [Planar match](../045_Science_Atlas/CubeTie.png) · [Derivation](../045_Science_Atlas/RESEARCH.md) |
| Spherical edge meetings | Select **First · A** and **Last · B**. Compare **Split graph** with **Graph + convex hull**. Pick E01 to highlight one line. Free extension activates comparison mode, with event grouping off. Width affects the scaled coordinates in JSON. | [Late crossing](../045_Science_Atlas/EdgeRays.png) |
| Face transport | Switch **Spatial mirror** to **Label swap**. Select a different target panel, then move the common bearing. Areas are computed in the transported frame. | [Folded representation](../045_Science_Atlas/RESEARCH.md) |

## Triad dynamics

| Instrument | Experiment |
|---|---|
| Cycle cover | **Growing mode 6**, **Decaying mode 1**, **Break symmetry**. Compare initial and final bins with the full separation trace. Repeated triads occupy bins 0, 4 and 8. [Derivation](../045_Science_Atlas/COVER.md) |
| Turning and capture | Compare the original and mirror. Test the opposed channel, whose signed area can vanish before alignment. The local update-41 refinement is separate from the paper's tail estimate. [Interval calculation](../045_Science_Atlas/CAPTURE_REVIEW.md) |
| Alternating branch | Compare a mirrored entrance and the fixed host. **Intensity split** discards the sign. Signed views distinguish parity. [Branch analysis](../045_Science_Atlas/PAPERS.md) |
| Intensity budget | Compare the two terms at g=.6668 and the overshoot example. The isolated update includes a positive quadratic contribution. [Budget](../045_Science_Atlas/SRG_KERNEL.md) |
| Six-ring response | Try **Square zero**, **Real split** and **Pair returns**. Detuning is scaled by τ⁴. Read the scaled coordinates before interpreting small raw differences. [Response](../045_Science_Atlas/DESKTOP.md) |

## Continuous clocks

| Instrument | Experiment |
|---|---|
| Clock return map | Compare **Early exit** and **Rescue**. Check the minimum of F before interpreting its mean increment. The plotted independent variable is phase turns. |
| Local clock stability | Compare below and above the threshold, then reverse the slope. The model is a continuous parent with an explicitly chosen local frequency law. |
| Signed periods | Compare the signed and squared coordinates of the prepared orbit. Vary the retained odd harmonics and the lag. The harmonic count controls the approximation. |

[Clock assumptions](../045_Science_Atlas/RESEARCH.md) · [Period reconstruction](../045_Science_Atlas/DESKTOP.md)

## Recursive maps

| Instrument | Experiment |
|---|---|
| Reciprocal shells | Use **2 ↔ ½** and compare the fixed and hinge cases. The optional SRG pair is an initial condition. The rational map does not follow from a decimal carry. |
| Signed grid | Compare exact zero to a tiny first-pass perturbation, and a singleton to two adjacent sites. Check the following step after the floor is reached. |
| Spectral ring | Increase lattice resolution while keeping the circumference and retained band fixed. Then vary elapsed time. The trace and the accumulated phase discrepancy answer different questions. |

[Reciprocal mathematics](../045_Science_Atlas/DESKTOP.md) · [SRG mathematics](../045_Science_Atlas/SRG_KERNEL.md)

## Sources

Open **Sources** or append **#atlas-sources**. Search terms combine by intersection. Try **phase_bridge_III rho** with **Formulas**, select **Claims** and search **transverse**, or filter **Files** to **Desktop/3**. Formula text uses source notation. Expand other locations to compare repeated formulas. Files with a direct instrument citation include a shortcut. Desktop citations show relative paths beneath the local Research folder. The local server does not expose arbitrary files. Opening a GitHub link requires network access.

A direct instrument link uses **#atlas-** followed by the identifier, for example **#atlas-cycle-cover**, **#atlas-edge-rays** or **#atlas-clock-return**. Exports carry the values for reconstructing a run independently of the link.

## Verification

Run from TriOcta_Lab in Command Prompt with the author's environment. Omit the snapshot arguments to run the self-contained tests alone.

~~~bat
conda activate torment
node tests\atlas_checks.mjs ..\tmp\physics-83a7c0f5
node tests\atlas_desktop.mjs
node tests\atlas_cover.mjs
node tests\atlas_srg.mjs ..\tmp\physics-83a7c0f5
node tests\atlas_papers.mjs ..\tmp\physics-83a7c0f5\papers\NATIVE_TURNING_CAPTURE_COMPANION\publication\v0.1\evidence\accepted_capture\submitted\data\CERTIFICATE.json --grid
node tests\cube_checks.mjs
call ..\..\..\research_reference\VERIFY_REFERENCE.cmd
~~~

The optional browser smoke test requires a running local server, installed Firefox and an unused profile directory. Supply the actual port.

~~~bat
set "PROFILE=%TEMP%\TriOcta-Atlas-%RANDOM%-%RANDOM%"
mkdir "%PROFILE%"
node tests\browser.mjs "%PROFILE%" 49739 atlas
~~~

The browser test reads the export blobs before saving, exercises the 62 presets, checks desktop and narrow layouts and verifies that the existing run count and active readouts are unchanged. It does not certify the operating system download dialog.
