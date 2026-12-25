"""Bind all v4.0 tools to the TORMENT step while retaining their history writer."""
from pathlib import Path
import sys

# Direct launches from this directory also resolve the app-local kernel.
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from kernel_torment import ModelParams, ModelState, TriOctaPhaseLockModel as Torment
from reference_core import TriOctaPhaseLockModel as Historical


class TriOctaPhaseLockModel(Torment):
    # This function records the current sample, then dispatches self.step().
    # There is just one state. Historical.step is never used here.
    run = Historical.run
