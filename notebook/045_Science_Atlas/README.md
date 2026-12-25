# 045 · TriOcta Lab science atlas

Local review for Hilmir · 24–25 December 2026 · [Research notebook](../START_HERE.md) · [Lab guide](../TriOcta_Lab/ATLAS.md) · [Launcher](../TriOcta_Lab/Start%20Lab.cmd)

**Four desktop collections and four GitHub directories led to 14 observational instruments.** The review concerns geometry, discrete and continuous mathematics, measurement and numerical evidence. The memory architecture stays outside the study. All comparisons use explicit inputs. Nothing in this addition changes a TORMENT coefficient, writes into a live run, selects a crystal shape for the kernel or enables a new coupling.

## Start here

1. **Twisted hex crystal → Cube turn → Top.** Both crystal hands project onto the six corners of the opposing tetrahedral faces at the 30° transfer. Reset the view to see the separation in height. At width 1 the special offset is 1/6. At width 0.84 it is 0.14.
2. **Twisted hex crystal → Fixed gap → Sweep.** The crystal grows and twists while the squared difference of its two section radii stays at \(2a^2 l(1-l)\) at depth l. Adjust the depth to change that difference. [Derivation and scope](RESEARCH.md)
3. **Cycle cover → Decaying mode 1 → Break symmetry.** At fixed initial disturbance norm, adding a normalized component of mode 6 with relative amplitude 0.001 produces an apparent recovery followed by growth. The transverse distance falls from \(10^{-5}\) to \(4.19318\times10^{-8}\) at update 14 and reaches \(2.01169\times10^{-4}\) at update 110. [Symmetry and controls](COVER.md)
4. **Turning and capture → Original turn.** With fixed coefficients and the six initial coordinates varied independently by ±10⁻⁹, a local interval calculation places first entry at 41. The published sufficient bound and its tail estimate stay at 50. [Independent review](CAPTURE_REVIEW.md)

[Overhead registration](CubeTie.png) · [Crystal controls](Atlas.png) · [Spherical extensions](EdgeRays.png) · [Capture](Capture.png) · [Source browser](Sources.png) · [Phone layout](AtlasMobile.png)

## Source map

| Material | How it was used | Review |
|---|---|---|
| [Desktop 1–4](C:/Users/Notandi/Desktop/Research) | Six main PDFs, supplements, bounded array checks and duplicate editions. The prepared RX orbit is a mathematical comparison only. | [Desktop mathematics](DESKTOP.md) |
| [papers](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers) | All 41 directories grouped by problem. Native, historical, observational and exchange premises stay separate. | [Papers](PAPERS.md) · [TURN refinement](CAPTURE_REVIEW.md) |
| [SRG_REDISCOVERY](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY) | Fifteen paper families, final bridge, five separate motion studies. Checked selected original tables without running archive programs. | [SRG and kernel](SRG_KERNEL.md) |
| [kernel_physics](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/kernel_physics) | Authority, phase convention, geometry, covering, diagnostics, handoff and comparison boundaries. The published code is a source of definitions. | [Kernel boundaries](SRG_KERNEL.md#kernel-boundaries) · [Cover](COVER.md) |
| [research](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/research) | Seven branches including the nine mathematical atlas entries and supplements, phase bridges, fold, crystal and spherical extension records. | [Geometry and clocks](RESEARCH.md) |

### What carries across experiments

The [historical comparison](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/KERNEL_HISTORY_AND_COMPARISON/source/KERNEL_HISTORY_AND_COMPARISON_v0.1.md#L15) distinguishes production TORMENT, its independent historical reference and the current physics kernel. For comparisons the recurrence, three coefficients, step order, phase convention and initial state must match. The scaled historical triple and the all-ones L01 case are available separately in Cycle cover. I treated Nornweave as background context. The four pinned trees supplied no separately named Nornweave law in the searched Markdown, TeX or Python sources, so this review makes no claim of system-level equivalence.

- **A scalar can stay fixed while the underlying configuration changes.** The crystal's squared gap loses the hand and height sign. The signed period in the prepared RX orbit is twice its stock period. Squaring the alternating branch loses parity. Each has its own algebra and controls.
- **A maximum growth direction can be absent from one preparation.** The half-shift and conjugation symmetry of the odd imaginary disturbance excludes the even imaginary bins. The mixed control exposes what a short trace would miss.
- **A single-step identity is weaker than persistence.** A signed-grid floor can be reached exactly, then lost on the next pass. A positive clock drift describes completed turns and can coexist with exit on the first turn. A small two-step residual can describe a fixed point.
- **A common symbol does not identify a model.** The phase coefficient in a discrete map, a diagonal rational-map parameter and a section depth are independent. Paper-A dynamics, continuous parent, SRG lattice, archive experiments and display operations are labelled separately.

### Results to keep beside the positive cases

| Observation | Qualification or negative result |
|---|---|
| Six-ring response | At τ=.001 a second defective crossing lies between u=.698365 and .698366. The interval of real roots ends. The scaled phase block alone cannot determine nonlinear attraction. |
| Reciprocal diagonal | λ=.4 exchanges 2 and ½. The positive two-cycle branch below ½ corrects an exclusion in the earlier argument. The nontrivial fixed pair belongs above 5/2. |
| Intensity at g=.6668 | At unit splay with zero onsite term the total 3 becomes 3.00240048 under the isolated graph stage. The negative linear term alone has the wrong sign for the change. This does not attribute a historical full-run signal to a single term. |
| Alternating branch | All 5,001 selectable offsets passed numerical closure. Continuum attraction across the entire interval remains open. |
| Signed periods | The prepared nonlinear orbit reproduces the signed return. Generic recurrence after empty launch does not follow. |
| Engine C | The narrower signed-damping comparison misses phases 17 and 57. The combined checks and historical rules retain their original domains. |
| Timing | The same positive first-turn integral gives early exit at κ=0 and survival at κ=8 for the chosen linear clock. A frequency slope threshold describes linear stability only. |

## Inventory and editions

The repository was read from [83a7c0f5e21e1314a7fcf542dafebd2556433ff7](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/) in a separate checkout. The user's working checkout was left in place. All Git file hashes below use committed bytes. Windows working-tree newline conversion is irrelevant to this comparison.

| Collection | Standalone paths |
|---|---:|
| SRG_REDISCOVERY | 1,580 |
| kernel_physics | 84 |
| papers | 4,014 |
| research | 240 |
| Desktop 1, 2, 3, 4 | 3, 2, 2, 262 |
| Total | 6,187 |

- [File inventory](inventory.csv) contains 5,023 distinct SHA-256 values. There are 624 repeated-content groups and 1,164 extra copies. A matching byte sequence may be an empty record or an evidence copy. Four of the six desktop primary PDFs match repository PDFs byte for byte.
- [Archive index](archive_members.csv) records 13,797 non-directory member occurrences, including nested ZIPs, with 9,488 matches to standalone files. No entry hit the recursion, size or ratio guards. NPZ files count as scientific datasets. Archive member totals are separate from standalone totals.
- [Edition check](editions.csv) verifies all 760 in-scope R2 source paths against their recorded SHA-256. The accepted reference package was read separately. Its installation verification passed for 1,216 accepted members. No previous edition was relabelled or published.
- [Locator crosswalk](locators.csv) preserves 4,468 of the 4,574 manual locations in the requested paths. All included line numbers lie inside byte-matching files. The remaining 106 are outside the four repository roots. The Lab also exposes 94 catalog records and 236 claims with in-scope source links. These are documentary references.
- [Display index](displays.csv) detects 13,653 candidate display blocks in standalone Markdown and TeX, grouped into 7,145 distinct normalized texts. It strips labels and tags and collapses whitespace. It does not identify mathematically equivalent expressions, split multiline derivations into equations, parse all TeX macros or count inline and PDF-only formulas. A repeated string can have different hypotheses in different papers. Follow the source link.
- [Counts](counts.json) include 219 standalone PDFs, 187 byte-distinct documents and 1,751 pages across those documents. Page text extraction is a coverage check. The source reviews cover the mathematical families, major documents, selected evidence and controls. They do not constitute a line-by-line proof audit or a rerun of every archived simulation.

## Rebuild and validation

[Build script](build_atlas.py) · [Index and link checks](verify_atlas.py) · [Checks and command lines](../TriOcta_Lab/ATLAS.md#verification) · [Previous laboratory validation](../TriOcta_Lab/VALIDATION.md)

Run `python -B verify_atlas.py` from this review directory in the activated environment to check the inventories, local links, original Desktop hashes and repository targets against the pinned Git tree. The optional first argument selects a different checkout containing the same commit.

The application uses the generated local data directly. Rebuilding is optional. From this folder in Command Prompt with the author’s environment active, run `python -B build_atlas.py`. The two optional arguments are the path of a Git repository containing the pinned commit and the path of the desktop Research directory. Without arguments the script uses the local review snapshot and the desktop's 1–4 subfolders. The accepted R2 installation is read at its existing relative location. The script rewrites only the review indexes and the two generated atlas data files. Rebuilding against changed desktop contents creates a different inventory.

No GitHub changes, external messages, native kernel edits or memory-system integration were part of this review.
