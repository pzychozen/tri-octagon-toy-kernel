# Recursive Numerical Operators Lab (TGMO / RPCO / REFU)

This repository accompanies the paper:

> **An Experimental Framework for Exploring Recursive Numerical Operators**  
> TGMO, RPCO, and REFU as a Reproducible Computational Laboratory

It contains a small, reproducible experimental framework for exploring the behavior of recursive numerical operators acting on discrete fields. The project is **exploratory and methodological**, not a physical model.

---

## Overview

The framework implements three core components:

- **TGMO** — Toroidal Grid Modulation Operator  
  A discrete toroidal Laplacian acting on 2D or 3D fields.

- **RPCO** — Recursive Phase-Compression Operator  
  A logarithmic-domain compression operator with bounded output.

- **REFU** — Recursive Field Update  
  A composite update rule combining:
  - TGMO diffusion  
  - Optional nonlinear injection  
  - Global modulation via a deterministic memory curve `H(t)`  
  - Optional RPCO compression  

An interactive Streamlit app is provided to explore the system visually and export diagnostics.

This work does **not** claim physical interpretation. It provides a computational instrument for experimentation.

---

## Files in this archive

- `app.py`  
  Streamlit application for running experiments, visualizing fields, and exporting metrics.

- `tgmo.py`  
  Implementation of the Toroidal Grid Modulation Operator (TGMO).

- `refu.py`  
  Implementation of RPCO, REFU, and the memory kernel `H(t)`.

- `paper.pdf` (or similar)  
  The accompanying manuscript describing the operators, implementation, diagnostics, and scope.

---

## Requirements

Python 3.9+ recommended.

Main dependencies:
- numpy
- streamlit
- matplotlib (optional, for plotting in app)

You can install dependencies with:

```bash
pip install numpy streamlit matplotlib


Author

Hilmir Frímann Halldórsson
with assistance from ChatGPT (OpenAI)
