# Three-Way crossings and equilibria

[Read the three-page mathematical corrigendum](three_way_corrigendum.pdf) · [Edit the LaTeX](three_way_corrigendum.tex) · [Regenerate the plots](figures.py)

Research working paper v0.1, 31 December 2026. Original model by Hilmir Frímann Halldórsson. AI-assisted analysis with Codex. The scope covers Appendix C and the scalar fixed-point equation. The gravitational-wave model, simulations and detector predictions have not been independently validated by this calculation.

## Reading the two records

The [original file](https://zenodo.org/records/17240087/files/three_way_final_draft.pdf) carries the date 1 May 2025. [Zenodo record 17240087](https://zenodo.org/records/17240087) is a multi-file deposit dated 1 October 2025 and has a different title. The file checked here matches the deposit's file entry of 746,318 bytes and MD5 `8da3bb6166efc8056447ad307973f391`. This identifies the file despite the record title.

The [5 October 2026 reconstruction](https://github.com/pzychozen/trioctagon-physics/tree/main/papers/three_way_reconstruction) already distinguishes the printed coefficients, pole conditions, common-factor cancellation and level sets. The present note includes a compact derivation, a local test of the extra visible marker, an optional factor-pair measurement and the finite-gain phase portrait. The plotted mark is identified visually only. The proof excluding another crossing does not depend on reading coordinates from the plot.

## Building

Use Tectonic with the Times New Roman, Arial and Cambria Math fonts installed. The two vector figures are included. To rebuild the document from this directory, run the following command.

~~~text
tectonic three_way_corrigendum.tex
~~~

To regenerate the plots first, use Python 3 with NumPy and Matplotlib. In a Command Prompt with the research environment available, run

~~~cmd
conda activate torment
python -B figures.py
tectonic three_way_corrigendum.tex
~~~

The script recomputes the curves, splits the plotted intervals at actual poles, and checks the exact rational values at the two ordered extremes. It also checks the finite-gain example numerically. The derivations are in the paper. Rebuilding can change PDF bytes with different font or software versions.
