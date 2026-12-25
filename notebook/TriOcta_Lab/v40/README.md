# Toy Model v3 — TriOcta ↔ RSB Experimental Framework  
A Reproducible Numerical Laboratory for Recursive Spectral Dynamics

This repository contains the full implementation of the Recursive Spectral Branching (RSB) engine, the TriOcta phase-lock subsystem, and the unified toy UI used throughout the accompanying paper. All simulations and figures in the publication can be reproduced directly from the scripts listed below.

---

## Code Layout & Entry Points (Reproducibility Note)

The codebase is intentionally modular: each conceptual block of the RSB framework corresponds to a dedicated file.

### **rsb_model.py**
Core engine implementing the Recursive Spectral Branching map.  
Defines:
- `RSBParams`
- `RSBModel`
- Update operators: channel recursion, spectral drift, helicity mixing, reinforcement, contraction.

### **diagnostics.py**
Top-level analysis pipeline. Computes:
- Distance drift `d(t)`
- Spectral variance `σ_spec²(t)`
- Dominant band
- Spectral entropy
- Regime classification

### **rsb_param_scan.py**
Exhaustive parameter-sweep module. Produces:
- Per-α summaries  
- Regime histograms  
- Aggregated tables

### **rsb_entropy_demo.py**
Demonstrates spectral-entropy timelines across multiple α values.

### **rsb_spectral_demo.py**
Generates waterfall spectra, final-time band energies, and classifier overlays.

### **rsb_spectral_viz.py**
Centralized visualization utilities for:
- Waterfall plots  
- Entropy + band-tracking timelines  
- Multi-α overlays

### **toy_ui.py**
Interactive interface combining  
(i) the TriOcta phase-lock subsystem and  
(ii) the RSB spectral engine.  
Supports:
- Live α-sweeps  
- Parameter exploration  
- Instant visualization of collapse, oscillations, and transitional behaviour

All main figures in the paper are reproducible from these scripts using the parameter values stated in the captions.

---

## Using the RSB Engine as an Experimental Lab

The RSB model acts as a compact numerical laboratory for studying spectral collapse, metastable attractors, and oscillatory regimes in recursive maps.

### **Typical workflow**

1. **Select physical parameters**  
   Set `(κ_L, μ, γ, η)` in `rsb_model.py`.

2. **Choose contraction strength α**  
   Use:
   - `rsb_entropy_demo.py`, or  
   - the α-slider in `toy_ui.py`.

3. **Run the simulation**
   ```python
   psi_hist = RSBModel(params).run(n_steps, seed)
    Analyze
    stats = analyze_rsb_history(psi_hist)

    Produces:
        d(t), σ_spec²(t), h(t)
        spectral energy E_m(t)
        dominant band m₀(t)
        spectral entropy H(t)

    Inspect visualizations

        Waterfall spectrum
        Final-time energy distribution
        Entropy timeline + dominant band
        Multi-α composite timelines

    Map regimes with rsb_param_scan.py
    The classifier identifies:

        Class I: oscillatory / reversible
        Class II: structured attractor
        Class III: spectral collapse
        Transitional: boundary behaviour

This setup makes the toy model a controlled testbed for exploring how spectral geometry, contraction, helicity, and reinforcement interact to produce order, metastability, or collapse.

---------------------------------------------------------------------------------------------------------------------------------------------------------------------
#############################################################
%%%%%             What changed in PATCH 3.3:            %%%%%
#############################################################

# Toy_Model_v3.3 — Summary of Additions & How to Use the UI

## 1. What We Added / Changed (Simple Summary)

### A. UI Improvements in `toy_ui.py`

**RSB regime overlay**
- Small text box in the figure margin now displays:
  - regime label (using `meta_label` if available),
  - final spectral entropy `H(T)`,
  - final dominant band `m₀(T)`.

**`run_rsb_once(...)` helper**
- Centralizes:
  - building an `RSBModel`,
  - running it,
  - calling `analyze_rsb_history(...)`.
- Ensures UI and `run_sim.py` share **identical diagnostic logic**.

**`format_regime_summary(...)`**
- Converts `rsb_stats` into human-readable text:
  - `Regime: Class I_spec (oscillatory / reversible)`
  - `H(T) ≈ ...`
  - `m₀(T) = ...`
- Uses:
  - `spectral_entropy_series` → `H(T)`
  - `dom_band_series` → `m₀(T)`
  - `_REGIME_VERDICT` → interpretations (I/II/III → reversible / attractor / collapse)

**RSB seed slider**
- New integer slider `0–999`.
- The value is used as the RNG seed when clicking **RSB: single run**.

---

### B. TriOcta → RSB Coupling

Introduced: alpha_eff, mu_eff, gamma_eff = tri_to_rsb_params(tri_obs, base_alpha)


Based on the latest TriOcta observables (`J_eff(t)`):

- `J_norm` (coherence strength) makes `alpha_eff` stronger/weaker.
- `J_sign` (chirality) tilts `mu_eff`.
- Coherence modulates `gamma_eff`.

So now RSB **bends** according to the TriOcta run.

---

### C. RSB State Tracking

After each **RSB: single run**, the UI stores:

last_rsb_stats
last_rsb_seed


This enables the new button:

### **RSB: seed info**
Prints a detailed seed-level summary:

- regime label  
- `H(0), H(T), ΔH`  
- collapse time `(t_collapse_10pct)`  
- final `m₀(T)`  
- visited bands  
- number of band switches.

---

## 2. Changes in `diagnostics.py`

### Seed-aware diagnostics

`analyze_rsb_history(...)` now has signature:

```python
analyze_rsb_history(..., verbose=False, seed=None)

It now builds stats with:
    d_series
    sigma_spec_series
    h_series
    E_t_m
    dom_band_series
    spectral_entropy_series

Then builds:
    T = len(spectral_entropy_series)
    t_axis = np.arange(T)

Then calls:
    seed_summary = summarize_rsb_seed(stats, t=t_axis, frac=0.10, seed=seed)
    stats["seed_summary"] = seed_summary

Meta-labels
A preliminary refinement of regime classification:
    stats["meta_label"] = "Class III_fast"  or  "Class III_slow"

based on collapse time.
This is experimental but already scientifically useful.


3. How to Use the Current UI (Simple Steps)

  A. TriOcta Side
    Launch:
    python toy_ui.py

    Adjust sliders:
      ε — nonlinearity / timestep
      g — coupling strength
      k₃ scale — third potential well
      noise σ — measurement noise for (κ, Z, J_eff)

    Click Run TriOcta:
      Updates J_eff(t) and (κ, Z) trajectory.

Internal state is stored → used to compute alpha_eff, mu_eff, gamma_eff for RSB.

  B. RSB — Single Run Mode
    Set RSB α slider (e.g., 0.0, 0.3, 0.6, 0.9)
    Set RSB seed (0–999)

(Optional) run TriOcta again to refresh coupling

    Click RSB: single run
    You will see:
      spectral-band evolution plot
      final spectral-energy plot
      entropy + dominant-band timeline
      Overlay displays:
      α_slider, α_eff, seed
      Regime: Class ...
      H(T) ≈ ...
      m₀(T) = ...

    RSB: seed info
      Prints the seed summary for the last run.
      Changing sliders does nothing until you click “RSB: single run” again.

  C. RSB — α Sweep
      Set a center α
      Click RSB: α sweep
      Multiple RSB runs are performed
      Multi-panel figure shows entropy + regime shifts across α

4. A Simple Button-Test Checklist
  4.1  TriOcta test
      Change ε or g
      Click Run TriOcta
  Expect J_eff(t) and (κ, Z) to update

    RSB overlay should NOT change

  4.2  RSB single run (fixed seed)
      Set α = 0.6, seed = 0
      Click RSB: single run
      Output should show Class I or Class III depending on α_eff
      Click RSB: seed info → detailed summary

  4.3  Change seed
      Change seed to e.g. 7
      Click RSB: single run
  Expect:
      Same regime class (in many cases)
      Different m₀(T)
      Different visited bands

  4.4  Change α
      With seed fixed, try α = 0.0, 0.1, 0.6, 0.9
  Expect:
      small α → no collapse
      large α → fast collapse

  4.5  TriOcta → RSB coupling
      Run TriOcta with moderate parameters
      Run RSB → check α_eff, mu_eff, gamma_eff
      Change TriOcta dramatically (big k₃-scale, different g)
      Run TriOcta again, then rerun RSB
  Expect different α_eff → changed RSB behaviour

5. Notes
      RSB collapse behaviour is extremely robust across seeds once α passes a threshold.
      TriOcta → RSB coupling now makes the whole system behave like a two-layer recursive engine.
      The UI now exposes seed-level diagnostics, crucial for analytical reproducibility.