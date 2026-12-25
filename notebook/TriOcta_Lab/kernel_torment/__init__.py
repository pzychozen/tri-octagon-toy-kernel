"""Minimal historical TriOcta core, reconstructed from closed Phase-1 records."""

from .core import TriOctaPhaseLockModel, apply_phase_triad_sync
from .params import ModelParams
from .state import ModelState

__version__ = "0.1.0"
__all__ = ["ModelParams", "ModelState", "TriOctaPhaseLockModel", "apply_phase_triad_sync"]
