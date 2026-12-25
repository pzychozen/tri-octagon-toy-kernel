# GM06 C24 evidence records

C24 is the documentary entry in [Appendix B, line 19](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/06_appendix.tex#L19). It remains pending in the Lean registry. The optional [checker](check_gm06.py) compares public files, their identifiers and the links between them. Passing this check establishes no scientific theorem.

## Reproduction

Prepare an unmodified checkout of [trioctagon-physics at 83a7c0f5](https://github.com/pzychozen/trioctagon-physics/tree/83a7c0f5e21e1314a7fcf542dafebd2556433ff7). From the toy kernel’s `lean` directory, supply the physics repository root as the only argument. In Command Prompt with the project environment available, run

```bat
conda activate torment
python -B check_gm06.py "PATH_TO_PINNED_TREE"
```

The script needs only the Python standard library. It reads local files with no network access and never runs programs in the physics tree. It prints aggregate counts on success and exits with code 1 for a record mismatch. The expected output is

```text
PASS GM06:C24 documentary check only
209 manifest entries, 128 selected files, 24 primary identities, 390 locators
24 crosswalk rows, 81 labels, 48 evidence links, 52 primary references
GM01-GM03 PDF receipt and saved GM04-GM06 records match. No suites rerun.
```

## What the counts mean

- The [publication manifest](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/PUBLICATION_MANIFEST.json) has SHA-256 `9d215af19a88db55af68a27084b8c253dc90270701e170d2d430388ed8ee7f5e`. All 209 listed files match their sizes and hashes. The selection list covers exactly the 128 entries in `evidence/` and `sources/`. The checker tries raw bytes first. For text it accepts a CRLF to LF conversion only if that reproduces the expected digest. It leaves PDFs, PNGs and NUL-containing files untouched.
- Each of the 24 primary copies matches its recorded size, SHA-256, Git blob ID and corresponding file at the pinned checkout’s original path. The Git identifier is recomputed over the blob header and file bytes. The checker validates the recorded revision and URL strings for the earlier source reference `ca22652d`. It does not query Git history or establish authorship.
- The 390 primary locators point to exact TeX labels and line numbers. The [crosswalk](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/CLAIM_SOURCE_CROSSWALK.json) contains 24 rows covering 81 labels. Manuscript source lines and saved TeX numbers and pages agree. All 52 primary references resolve against the locator list. The 48 Markdown evidence links agree with the structured rows and target hashes. Of these, 43 include a line that resolves to nonempty text and five identify whole files. The check leaves the scientific relevance of each passage to readers.
- C24 itself points to `app:evidence` and `tab:crosswalk` on page 14. It cites the scope document and the GM06 review. Its primary locator list is empty. The 24 flat sources serve the edition as a whole.
- The final PDF digest agrees with the build, verification and crosswalk records. The GM01–GM03 PDF agrees with its earlier publication receipt. The saved GM04, GM05 and GM06 result lists contain 78, 62 and 59 passing entries respectively. The six additional GM05 review assertions and the review’s written mention are checked separately. These are historical check groups.

The tested Windows checkout passed. A wrong repository root, an altered appendix label and a changed evidence file all failed as expected. The last two controls used in-memory copies. This check cannot certify private archives, the separate build environment, actual PDF layout, the correctness of saved computations or an external review.
