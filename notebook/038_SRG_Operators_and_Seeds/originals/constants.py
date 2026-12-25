# constants.py
# -*- coding: utf-8 -*-
from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Tuple
import math


@dataclass(frozen=True)
class Constant:
    key: str
    name: str
    value: float
    category: str = "misc"
    note: str = ""


# Keep this as the ONLY source of truth.
CONSTANTS: Dict[str, Constant] = {
    "pi": Constant("pi", "π (pi)", math.pi, "geometry"),
    "tau": Constant("tau", "τ (tau = 2π)", 2.0 * math.pi, "geometry"),
    "e": Constant("e", "e (Euler's number)", math.e, "analysis"),
    "phi": Constant("phi", "φ (golden ratio)", (1.0 + math.sqrt(5.0)) / 2.0, "geometry"),
    "sqrt2": Constant("sqrt2", "√2", math.sqrt(2.0), "algebra"),
    "ln2": Constant("ln2", "ln 2", math.log(2.0), "analysis"),
    # Add more freely:
    # "gamma": Constant("gamma", "γ (Euler–Mascheroni)", 0.5772156649015329, "analysis"),
    # "zeta3": Constant("zeta3", "ζ(3) (Apéry)", 1.202056903159594, "analysis"),
}


def list_constants() -> List[Constant]:
    """Sorted list for dropdowns."""
    return sorted(CONSTANTS.values(), key=lambda c: (c.category, c.name))


def get_constant(key: str) -> Constant:
    if key not in CONSTANTS:
        raise KeyError(f"Unknown constant key: {key}")
    return CONSTANTS[key]


def labels_and_keys() -> Tuple[List[str], List[str]]:
    items = list_constants()
    labels = [f"{c.name}  [{c.category}]" for c in items]
    keys = [c.key for c in items]
    return labels, keys
