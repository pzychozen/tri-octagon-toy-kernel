# Tri-Octagon Toy Kernel

**TriOcta Lab** is Hilmir Frímann Halldórsson’s local scientific application for exploring the Tri-Octagon model. The Observatory renders one TORMENT state on two nested shells. Separate experiments let you compare the model with historical runs, vary the geometry, and inspect what a measurement retains or loses.

[Lab manual](notebook/TriOcta_Lab/README.md) · [Research notebook](notebook/START_HERE.md) · [Science atlas](notebook/045_Science_Atlas/README.md) · [Lean proofs](lean/README.md) · [Verification records](notebook/TriOcta_Lab/VALIDATION.md)

![Twisted hex crystal and section measurements](notebook/045_Science_Atlas/Atlas.png)

## Run on Windows

Clone to a short, writable directory. The repository contains the application, its runtime data, eleven completed example runs, and research folders 001–045. A normal clone does not require Git LFS. First launch restores the SIMS reference locally and checks its SHA-256 digest. Allow roughly 1.5 GB for the checkout, Git history and restored reference, plus space for Conda and any new runs.

Open a Conda-enabled Command Prompt. If the `torment` environment already exists with the required packages, skip the environment creation line.

~~~bat
git clone https://github.com/pzychozen/tri-octagon-toy-kernel.git
cd tri-octagon-toy-kernel
conda env create -f environment.yml
conda activate torment
"Start Lab.cmd"
~~~

The Lab opens in the default browser on a loopback address. Keep the console open during runs. Use **Quit** in the Lab to close the server. To select a port and keep the browser closed, run `python -B notebook\TriOcta_Lab\lab.py --no-browser --port 49739`.

## First experiments

| Workspace | Try this |
|---|---|
| Observatory | Load seed 24. Compare the shared phase state at the two shell sizes. |
| Observations → Cube geometry | Turn the nested cubes through one corner transfer and watch the active contacts. [Geometry](notebook/TriOcta_Lab/CUBE.md) |
| Math atlas → Twisted hex crystal | Choose **Cube turn**, then **Top**. Reset the view to check the height differences behind the planar match. [Derivation](notebook/045_Science_Atlas/RESEARCH.md) |
| Math atlas → Cycle cover | Compare a decaying disturbance, a growing one and a small mixture at fixed starting norm. [Measurements](notebook/045_Science_Atlas/COVER.md) |
| Math atlas → Sources | Search claims, formulas and source locations. The offline index links to the [pinned physics repository](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7). |
| Scans and Run library | Run a short scan, inspect recorded arrays, and export measurements. New run directories are ignored by Git. |

## Check the installation

From the repository root in the activated environment, run these checks.

~~~bat
cd notebook\TriOcta_Lab
python -B release_data.py
python -B tests\smoke.py live srg alignment
python -B tests\sims_checks.py
node tests\atlas_checks.mjs
~~~

[Atlas tests](notebook/TriOcta_Lab/ATLAS.md#verification) cover all 14 instruments. Some optional source audits require the original desktop collections, external physics checkout or accepted reference manual. These inputs are separate from the runnable distribution. Historical reports preserve their original evidence paths and version information.

## Check the mathematics with Lean

The optional [Lean 4 library](lean/README.md) starts with the geometry of the folded shell and the exact deterministic update. It includes proofs of the three-site half-turn, the sharp radius bound, the nonlinear cycle lift and the conditions for a phase return. Each result in the [theorem index](lean/THEOREMS.md) links to its formal statement and proof. The [claim register](lean/COVERAGE.md) identifies complete, partial and pending coverage across the paper catalog.

With Git, [elan](https://github.com/leanprover/elan) and Python 3.10+ installed, open a terminal at the repository root.

~~~text
cd lean
python verify.py --prepare
~~~

The check runs independently of the Lab. It verifies exact mathematical statements under their stated assumptions. Numerical experiments and the Python implementation retain their separate tests.

## Evidence and scope

The repository distinguishes native recurrence, fixed geometry, historical reconstructions, new observational tools and proposed extensions. See the [research map](notebook/045_Science_Atlas/README.md) for numerical refinements, counterexamples and unresolved questions.

This is a private project snapshot. The local research archive includes original manuscripts, provenance records and historical paths. Check applicable rights and contact details before redistributing any of those materials. No new licence is granted by this upload.
