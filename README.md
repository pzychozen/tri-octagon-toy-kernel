# Tri-Octagon Toy Kernel

**TriOcta Lab** is a Windows application for exploring how three coupled oscillators move together. In the Observatory, three octagonal panels fold into a shell. A clock hand on each panel shows the phase of one oscillator.

Play a recorded run, turn the geometry in 3D, or change the coupling and run your own experiment. The Lab runs locally and opens in your browser.

[Get started](#run-on-windows) · [Take the tour](#a-first-tour) · [Lab manual](notebook/TriOcta_Lab/README.md) · [Geometry papers and labs](notebook/geometry/README.md) · [Research notebook](notebook/START_HERE.md) · [Clock experiments](experiments/README.md) · [Lean proofs](lean/README.md)

![TriOcta Lab showing the three phase hands on nested teal and orange shells above the timeline for seed 24](docs/images/observatory.png)

## Run on Windows

You’ll need **Git** and **Miniconda or Anaconda**. Allow about **2 GB** for the repository and its data, plus space for the Conda environment and your own runs.

Open **Anaconda Prompt** and run these commands once to download the Lab and install its dependencies. If you already have a compatible `torment` environment, skip the last command.

```bat
git clone https://github.com/pzychozen/tri-octagon-toy-kernel.git
cd tri-octagon-toy-kernel
conda env create -f environment.yml
```

Start the Lab from the same prompt.

```bat
conda activate torment
"Start Lab.cmd"
```

**Next time**, double-click `Start Lab.cmd` in the project folder. Keep the console open while you work. When your run finishes, select **Quit** in the Lab to stop the local server.

## A first tour

### 1. Which parts of the picture belong to the model?

The **Observatory** opens with a saved run. Drag the timeline to move the three hands, then leave the time fixed and move the **Inner** slider. The orange shell changes size while the phase readings stay put. Both shells show **one shared simulation state** from the TORMENT kernel.

### 2. Why does a spinning cube change size?

Select **Cubes ↗** below the model, then **Spin & resize**. Each cube changes size to stay in contact with its three panels. Select **30°** to pause where three edges touch. Choose **3D view** and drag to see the contacts from the side. At **60°**, the opposite corners take over.

| Looking down the axis at 30° | The same contacts in 3D |
|---|---|
| [![Three highlighted cube edges touching the panels in axial view](docs/images/cube-axis.png)](docs/images/cube-axis.png) | [![Side view of the nested cubes and the three edge contacts](docs/images/cube-side.png)](docs/images/cube-side.png) |

### 3. Can two clocks have the same average drift and different outcomes?

Open **Math atlas → Clock return map**. Under **Compare presets**, switch from **Early exit** to **Rescue**. Watch the turquoise curve against the dashed zero line on the right.

| Preset | Turn drift | First-turn minimum | What happens |
|---|---:|---:|---|
| [Early exit](docs/images/early-exit.png) | 0.1415184 | −0.1346885 | The trajectory hits the boundary before completing one turn. |
| [Rescue](docs/images/rescue.png) | 0.1415184 | +0.0710901 | The trajectory stays above the boundary and completes all four displayed turns. |

The average describes a whole turn. The minimum tells you whether the clock can finish the first one. This experiment uses its own continuous clock and leaves the Observatory run unchanged.

## Explore further

| If you want to… | Start here |
|---|---|
| See why two forward clocks give 11 | [Open the study and 39 separate Lean results](notebook/geometry/forward11/README.md) or [download the clock lab](https://github.com/pzychozen/tri-octagon-toy-kernel/raw/refs/heads/main/notebook/geometry/forward11/Forward11.html). |
| See where the octagon comes from | [Download eight offline labs and the paper](https://github.com/pzychozen/tri-octagon-toy-kernel/raw/refs/heads/main/notebook/Geometry_Labs.zip). Open **05-The-3B-clock → Find the octagon**. [Read the result](notebook/geometry/exchange/README.md) or [check the 856 geometry theorems](notebook/geometry/lean/README.md). |
| Count turns from two types of crossing | [Two families and the order of a journey](notebook/geometry/families/README.md) · [Minimum states for every winding limit](notebook/geometry/families/States.md) · [Counting walks with identical totals](notebook/geometry/families/Counting.md) |
| Explore three zeros and two twelves | [Observer merger and crossing order](notebook/geometry/zeros/README.md) · [Where the two grids of twelve come from](notebook/geometry/zeros/Twelves.md) · [Why only step eight has rank equal to span](notebook/geometry/zeros/Span.md) |
| Compare runs or export measurements | Open **Scans** or browse the eleven examples in **Run library**. See the [Lab manual](notebook/TriOcta_Lab/README.md). |
| See how the geometry controls contact | Follow the [cube construction](notebook/TriOcta_Lab/CUBE.md) and the [inner gate experiment](notebook/TriOcta_Lab/HARMONICS.md). |
| Fit the five Platonic solids to the folded shell | Open [Solids](notebook/TriOcta_Lab/SOLIDS.md) and try **Tetrahedron → Edge contact at 60°**. Compare the [Lean proofs](lean/PLATONIC.md). |
| Follow a return and watch the pole reverse | Open **Torus return** for [four replay modes](notebook/047_Torus_Return/README.md), [the mirror tests](experiments/NGI_17_Mirror/README.md) and [their Lean results](lean/TORUS_RETURN.md). |
| Trace a return back to its exit | Open **Cube geometry → Pin clocks → Arrival pins**. Compare [two rejected returns in seed 24](experiments/NGI_21_Spring/README.md), then hide the outer records. |
| Find a missed encounter | Choose **Missing events** in Arrival pins. See [how later observations reveal an unseen reversal](experiments/NGI_22_Recovery/README.md). |
| Find where a lens crosses a panel | Open **Cube geometry → Rhombi & lenses** and compare [the views at 28.5°, 30° and 31.5°](experiments/NGI_20_Mirrors/README.md). |
| Bring three directions toward one center | Open **Torus focus** and compare [three rings, the size scan and opposed drives](notebook/046_Toroidal_Focus/README.md). |
| Test what survives disconnection | [Portal gate](notebook/TriOcta_Lab/PORTAL_GATE.md) gives the inner and outer systems independent states in a separate experiment. |
| Learn how one clock teaches another | Explore [NGI 05–28](experiments/README.md) or [watch the receiver decide when to pause](experiments/NGI_15_20261226/README.md). |
| Learn from a withheld launch | Examine [the spring report](experiments/NGI_27/README.md) and [what a single reply can reveal](experiments/NGI_28/transfer/README.md). |
| Move one measurement | Open [Offbeat](experiments/NGI_28/Offbeat.html) in a local copy. The [related flow studies](https://github.com/pzychozen/navier-stokes-three-pins) use return paths and two tilting frames. |
| Trace an equation to its source | Search **Math atlas → Sources**, browse the [14 instruments](notebook/TriOcta_Lab/ATLAS.md), or follow the [research map](notebook/045_Science_Atlas/README.md). |
| Check a mathematical result | Start with the [folded shell](lean/README.md) or [local attraction along the alternating branch](lean/CORRIDOR.md). The [claim register](lean/COVERAGE.md) distinguishes complete, partial and pending proofs. |

## Setup help and verification

<details>
<summary><strong>Launch options and troubleshooting</strong></summary>

- **Windows reports a path error.** Choose a short folder path where you can write files, then clone the project there.
- **Conda can’t find the environment.** Open Anaconda Prompt in the project folder and run `conda env list`. If `torment` is missing, run the environment creation command above.
- **The browser tab closed.** Reopen the exact `http://127.0.0.1:…/` address printed in the console. Closing a tab leaves the server running.
- **Choose a port without opening the browser.** Run `"Start Lab.cmd" --no-browser --port 49739` from the project folder.
- **Reference data.** A normal clone includes the application, example runs and research folders 001–047. Git LFS is unnecessary. The first launch unpacks the SIMS reference locally. Each launch checks its SHA-256 digest. If the Lab reports unexpected SIMS data, move the file it names to a backup location and relaunch.

</details>

<details>
<summary><strong>Check the application and sample data</strong></summary>

From the project folder in Anaconda Prompt, run these checks.

```bat
conda activate torment
cd notebook\TriOcta_Lab
python -B release_data.py
python -B tests\smoke.py live srg alignment
python -B tests\sims_checks.py
node tests\atlas_checks.mjs
```

See the [verification records](notebook/TriOcta_Lab/VALIDATION.md) for test coverage. Some optional source audits need the original research collections, the [pinned physics repository](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7) or the separate reference manual. The Lab runs without those external collections.

</details>

<details>
<summary><strong>Verify the mathematics with Lean 4</strong></summary>

The [proof library](lean/README.md) is optional. It checks theorems under their stated assumptions. The numerical simulations and Python implementation have separate tests.

With Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or later installed, open a new terminal in the project folder. Allow several additional GB for the first build.

```bat
cd lean
python verify.py --prepare --staged
```

On later runs, use `python verify.py` from the `lean` folder. Browse the [theorem index](lean/THEOREMS.md) or [GitHub verification runs](https://github.com/pzychozen/tri-octagon-toy-kernel/actions/workflows/lean.yml).

</details>

## Author and materials

Hilmir Frímann Halldórsson developed the Tri-Octagon research programme. The notebook preserves manuscripts, historical experiments and their original source references. This repository grants no new licence. Check the rights for individual materials before redistributing them.
