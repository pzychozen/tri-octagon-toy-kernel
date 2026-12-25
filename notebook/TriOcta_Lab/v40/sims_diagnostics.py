"""
sims_diagnostics.py

Minimal SIMS diagnostics for Patch 3.9.4-style runs.

Design goals
- Paper-focused: capture the smallest set of run-level quantities needed to reproduce
  the SIMS claims (delayed-onset instability with seed-invariant boundary, seed-dependent
  failure times) and to connect survival to emission activity.
- Runner-friendly: observational only; no coupling back into dynamics.
- Robust: works even when some events never occur (right-censoring).
"""

from __future__ import annotations
from dataclasses import dataclass, asdict
from typing import Any, Dict, Optional
import math


@dataclass
class SIMSRunRow:
    # "failure" and "activity onset" times (step indices)
    t_nonfinite: int          # first step where state becomes non-finite (or end+1 if never)
    t_first_emit: int         # first emission step (or end+1 if never)
    t_first_slip: int         # first slip step (or end+1 if never)

    # simple counts (redundant with many runners, but handy)
    emit_events_total: int
    slip_count: int

    # for bookkeeping / debugging
    theta_used: float         # reserved (kept for compatibility if you later add v_rec style)
    t_end: int


class SIMSDiagnostics:
    """
    Minimal, paper-specific SIMS diagnostics.

    How to use (typical runner):
        sims = SIMSDiagnostics(theta_used=0.0)
        for step_i in range(N):
            ... evolve one step ...
            sims.update_step(step_i, finite=finite_flag)
            if slip_happened: sims.on_slip(step_i)
            if emit_happened: sims.on_emit(step_i, n_events=1)  # or n_events=len(channels)
        sims_row = sims.finalize(t_end=N-1)
        # write sims_row fields into your summary.csv row
    """

    def __init__(self, *, theta_used: float = 0.0) -> None:
        self.theta_used = float(theta_used)

        self._t_nonfinite: Optional[int] = None
        self._t_first_emit: Optional[int] = None
        self._t_first_slip: Optional[int] = None

        self.emit_events_total = 0
        self.slip_count = 0

    @staticmethod
    def _censor(t: Optional[int], t_end: int) -> int:
        # Right-censoring convention: if event never happened, record end+1.
        return (t_end + 1) if t is None else int(t)

    def update_step(self, step: int, *, finite: bool) -> None:
        """Call once per step after you've determined finiteness for that step."""
        if (self._t_nonfinite is None) and (not finite):
            self._t_nonfinite = int(step)

    def on_emit(self, step: int, *, n_events: int = 1) -> None:
        """Call when an emission event occurs. n_events can be len(channels) if desired."""
        step_i = int(step)
        if self._t_first_emit is None:
            self._t_first_emit = step_i
        # count "events" in the same way your paper uses emit_events_total
        # (typically: +1 per step where any emission happens; or +len(channels) if per-channel).
        self.emit_events_total += int(n_events)

    def on_slip(self, step: int) -> None:
        """Call when a slip event occurs."""
        step_i = int(step)
        if self._t_first_slip is None:
            self._t_first_slip = step_i
        self.slip_count += 1

    def finalize(self, *, t_end: int) -> SIMSRunRow:
        te = int(t_end)
        return SIMSRunRow(
            t_nonfinite=self._censor(self._t_nonfinite, te),
            t_first_emit=self._censor(self._t_first_emit, te),
            t_first_slip=self._censor(self._t_first_slip, te),
            emit_events_total=int(self.emit_events_total),
            slip_count=int(self.slip_count),
            theta_used=float(self.theta_used),
            t_end=te,
        )

    def as_dict(self, *, t_end: int) -> Dict[str, Any]:
        """Convenience for merging into an existing summary row."""
        return asdict(self.finalize(t_end=t_end))
