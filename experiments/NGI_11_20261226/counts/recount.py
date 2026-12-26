"""Recount the original two local BV19 arrays, without replaying the system."""
from pathlib import Path
from collections import Counter
from fractions import Fraction
import numpy as np

import sys
if len(sys.argv)!=2: raise SystemExit("Pass the external BV19 results directory")
root=Path(sys.argv[1])
totals = Counter()
for run in range(2):
    with np.load(root / f"run{run}" / "arrays.npz", allow_pickle=False) as data:
        qualified = data["probe_valid"][:, 0].astype(bool)
        selector = data["probe_selector"][:, 0]
        changed = qualified & (selector[:, :, 0, 0] != selector[:, :, 1, 0])
    assert qualified.shape == (200, 2)
    assert qualified.sum(axis=1).tolist() == [0]*33 + [1] + [2]*166
    assert changed.sum(axis=0).tolist() == [54, 54]
    print(run, "qualified per bank", qualified.sum(axis=0), "changed per bank", changed.sum(axis=0))
    totals["q"] += int(qualified.sum())
    totals["c"] += int(changed.sum())
assert (totals["c"], totals["q"]) == (216, 666)
print(totals["c"], "/", totals["q"], "=", Fraction(totals["c"], totals["q"]))
