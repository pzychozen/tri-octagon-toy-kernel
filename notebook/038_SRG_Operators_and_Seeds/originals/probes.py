# probes.py
# -*- coding: utf-8 -*-
from __future__ import annotations
import numpy as np


def fingerprint_probe(theta2d: np.ndarray, c: float, w: float = 0.37, m: float = 3.0) -> float:
    """
    Nonlinear scalar probe (bounded, smooth):
      mean( sin(c*Theta) + w*cos(m*c*Theta) )
    """
    x = c * theta2d
    return float(np.mean(np.sin(x) + float(w) * np.cos(float(m) * x)))


def corr_pair(x: float, y: float) -> float:
    """Tiny helper for safe correlation-like reporting when we only have scalars."""
    # For now we keep this simple at the UI level. If you later store time-series arrays,
    # compute true correlation across time.
    if not np.isfinite(x) or not np.isfinite(y):
        return float("nan")
    return float(x * y)
