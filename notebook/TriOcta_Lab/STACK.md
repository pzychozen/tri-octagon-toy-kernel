# Layer stack

Open **Torus return → Stack layers**, or use **Observatory → Nested shells → Stack layers ↗**. You can also put `#stack` at the end of the running Lab address. If the Lab was open during the update, refresh the page once.

![Two layers on the shared Seed 24 timeline](Stack.png)

## Build the cube

Choose **3 × 3 × 3**. This creates 27 torus and kernel pairs centered on the shared origin. The default **Side** projection shows nine positions, three deep. **Axial** shows the same arrangement from above. Drag in **Orbit** to see all three depth planes.

| Side | Axial |
| --- | --- |
| [![Three columns and three levels](GridSide.png)](GridSide.png) | [![Three columns and three rows](GridTop.png)](GridTop.png) |

- **2 × 1 × 3** recreates [the six-layer arrangement](GridSix.png) with the same numbering. The left column reads 5, 4, 6 from top to bottom, and the right column reads 3, 2, 1. Its centers are regularized. The hand-placed draft remains separate.
- Set **X**, **Y** and **Z** to choose the number of columns, rows and levels, up to 27 layers in total. **Build grid** starts a new arrangement when the counts change. **Apply spacing** realigns layers of an existing grid while preserving their individual colors, sizes, spin, tick offsets and component choices.
- **XY spacing** and **Z spacing** measure center-to-center distances in outer panel widths. The initial values are 2.14 and 1.11. The unit outer torus diameter is approximately 2.438, giving a horizontal center distance of 87.8% of the diameter. Vertically, the unit shell spans 1.00 and the small ring guides extend to 1.064. Manual scaling and tilts change which shapes overlap.
- **Group depth copies** draws coincident layers once when their placement projects identically and orientation, scale, motion, tick shift, component choices and opacity agree. The selected copy takes priority, otherwise the nearest copy provides the color. Oblique views with more than 12 positions dim the rear layers. Uncheck the option to draw every copy at its original opacity.
- **Slice** isolates one plane of centers along X, Y or Z. **All layers** returns to the complete model. Changing the view never removes layers.
- For each axis, the center at index $i$, starting at zero, is $(i-(n-1)/2)d$ for count $n$ and spacing $d$. **Stack all** is a separate action. It flattens the grid into one vertical column.

## Colliding seeds

Start with **Overlap XYZ**. It builds 27 copies at XY pitch 2.14 and Z pitch 0.73. The ring diameter is about 2.44 and the vertical tube thickness about 0.805. There is room for contact on all axes. The ordinary **3 × 3 × 3** has vertical clearance at the default seed radius.

1. In **Side** view choose **Next collision**. A gold ring marks each hit and the right panel identifies a pair of layers and the two local launch ticks. A hollow dot marks the undeflected flight when the difference is visible. Play slowly or advance one tick to watch the rebound. The button searches ahead up to 120 ticks within the visible slice.
2. With the default Seed 24 replay and the overlapping grid, go to tick 0. The first contact across X is about 14.477, across Z about 26.007 and across Y about 29.279. These are fractional times on the simulated guides. Several layers can meet at once. In the first example 18 collisions project to just six locations in Side view. Try **Oblique** or select a slice.
3. Switch **Collisions** off to see the original guide motion. **Seed radius** is the radius of each moving sphere in world units. **Bounce** is normal restitution from 0 to 1. These controls are local to the view and are separate from the saved placement file. Radius and bounce apply uniformly across layers. The cumulative hit count includes all enabled tori, even those outside a viewing slice. Hiding a layer removes it from the simulation.

![Vertical collision in the overlapping lattice](Overlap.png)

### Mathematical scope

Each seed follows an existing scripted Torus return flight on a copy of the recorded clock. This is an additional contact simulation between copies. We treat the two incoming spheres as equal masses. We use at least 12 straight chords per tick, with finer steps for fast spin or short trips. For each substep we check the first approaching solution of $\|p+uv\|^2=(2r_s)^2$ in $0\leq u\leq 1$, where $p$ is relative position and $v$ is relative displacement. An initially overlapping, approaching pair can trigger at zero. Tangencies, separating pairs and same-layer pairs are excluded. A camera projection never enters that test.

With unit normal $n$ from B to A and coefficient $e$, the impulse on A per unit mass is $-(1+e)((v_A-v_B)\cdot n)n/2$. B receives the opposite impulse. Momentum conservation and energy tests apply to that instant. The subsequent guide adds a displacement $\Delta v\,a(1-a/H)^2$ for age $a$ up to $H$, at most 3.5 ticks and clipped to the remaining flight. Thus the deflected positions can affect later collisions before reconverging at the gap. The guide supplies an external constraint. Total energy need not be conserved during the return.

The solver permits one impulse per seed per substep, resolves earlier contacts first and reports conflicting candidates as deferred. A pair must separate beyond 1.06 diameters before retriggering. A deferred candidate may separate before the next sample. Very dense or coincident placements are an approximation. The impact overlay does not simulate solid torus walls or exchange messages between native kernels.

## Try it

1. Choose **Use seed 24**. The starting view places two copies on the Z axis. The upper copy turns 30° relative to the lower one.
2. Choose **Kernel only**, **Below** and **Add layer**. Click its colored number in the canvas or the list. Set **Scale** to 0.75 and **Turn** to 60°. The dot on the right of each row hides or shows a layer.
3. Use **Side → Move** to drag a layer vertically, then **Axial → Move** to adjust X and Y. **Orbit** rotates the camera. **Pan** or Shift-drag moves the view. The wheel zooms and **Fit** brings the visible layers back into frame.
4. Try **Opposed spin → Play**. The display rotations run in opposite directions. **Undo** restores your layout. **← Torus return** takes you back to the same replay tick.

## Stack and edit

- Keep from 1 to 27 layers. Use **Torus + kernel**, **Torus only** or **Kernel only**. **Duplicate** copies the selected settings with a fresh name and color. **In place** shares the selected center. **Above** and **Below** start there and skip occupied slots on the same axis when the gap is nonnegative.
- **Stack all** puts every layer on the Z axis in list order and centers the vertical span around zero. It includes hidden layers. **Gap** is measured between vertical bounds. A negative gap allows overlap. The arrows exchange Z positions. Each layer has a numeric **Z height**, its own scale, three rotation axes, X/Y offsets, opacity, spin and tick shift.
- **Reset layer** keeps its height, name and component choices. **Reset stack** restores the starting pair. Undo and redo keep up to 60 edits for the current page.
- **Save stack** exports a JSON layout. **Open stack** applies one to the current recording. Files contain layer settings and selection. Camera, cursor, flight rules and data stay in the Lab. A browser draft uses local storage for the current Lab address. The original editor’s draft stays in its previous, separate storage slot. **Restore draft** brings back that layout, or the first pre-grid copy when no previous draft exists. Undo works within the current page. Save a file before quitting because the next launch can use a different port.

## What the display means

Every layer reads the same recorded run and the same Torus return packet ledger. A copied layer adds no oscillator. The optional guided collisions change displayed trajectories while leaving arrivals and pole transitions as recorded. The native state, saved runs and return equations stay untouched.

One length unit is the outer octagon width. The renderer takes a point in the existing shell or torus, scales it, rolls it around X, tilts it around Y, turns it around Z and translates it to the layer center. For a layer with a displayed tick $t$, the additional turn in degrees is $360\,s\,t/P$, where $s$ is **Spin** and $P$ is the **Revolution** period under Torus return. The tick is the cursor plus **Tick shift**, held at the first and last replay samples. The orange and blue flight markings indicate the upper and lower ends. The clock hands use the three recorded channel phases on the outer panels. Kernel-only layers show the hands on both shells.

The vertical half-height of a tilted torus before scaling is $R\sqrt{n_x^2+n_y^2}+r$, where $R,r$ are the major and minor radii from [return-flow.js](web/return-flow.js) and $n$ is the upward direction in local coordinates. The shell bounds use its 18 welded vertices. Stacking uses the combined bounds of the enabled meshes, rounded to hundredths for placement. Rings, marker glows and labels are overlays outside this calculation.

## What Lean proves

[The four stack modules](../../lean/STACK.md) cover the centered grid, contact along one chord, the instantaneous impulse and each individual return displacement. A single kick peaks one third of the way through its lifetime. The relative tolerance in the Lab can suppress a very shallow crossing, even in exact arithmetic. The Lean examples and Node tests show where that happens.

## Checks

The Node checks in tests/impact-math.mjs and tests/impact-grid.mjs cover swept 3D contact, depth separation, glancing and direct responses, controlled returns, seeking, real replay geometry and the original ledger. Tests in tests/stack-browser.mjs exercise the collision and comparison controls.

Run from the Lab directory in a Command Prompt with `conda activate torment` and Node 24. The last command uses a temporary Firefox profile against an already running Lab. Supply its actual address.

```cmd
node tests/stack-math.mjs
node tests/impact-math.mjs
node tests/impact-grid.mjs
node tests/stack-browser.mjs http://127.0.0.1:49957/
```
