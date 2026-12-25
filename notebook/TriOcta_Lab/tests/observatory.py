"""Exercise playback and exports, including runs that leave the finite domain."""
import json
import os
import sys
import tempfile
from pathlib import Path

import numpy as np

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
os.environ["MPLBACKEND"]="Agg"
from catalog import defaults
from experiment import run

for g,lengths in [(.66,(5000,5000)),(.6625,(5000,5000)),(.665,(660,576)),(.6675,(451,378))]:
    for lam,n in zip((0.,.02),lengths):
        with tempfile.TemporaryDirectory(prefix="tri_live_") as d:
            try:
                os.chdir(d)
                p=defaults("live")|dict(g=g,lambda_phase=lam)
                run(p)
                doc=json.loads(Path("result.json").read_text(encoding="utf-8"))
                assert all(len(values)==n for values in doc["series"].values())
                assert doc["summary"]["finite_samples"]==n
                assert doc["rsb"]["j_samples"]==next((i for i,v in enumerate(doc["series"]["J_eff"]) if v is None),n)
                with np.load("history.npz",allow_pickle=False) as h:
                    assert h["Omega"].shape==(5000,3)
                    np.testing.assert_array_equal(h["t"][:n],doc["series"]["t"])
                    np.testing.assert_array_equal(h["dot_vec_macro"][:n]-h["dot_vec_chiral"][:n],doc["series"]["delta"])
                with np.load("rsb.npz",allow_pickle=False) as r:
                    np.testing.assert_array_equal(r["energy"],doc["rsb"]["energy"])
                print(g,lam,n,"OK")
            finally:
                os.chdir(root)
