"""Offline regression. --originals runs only the three reviewed, hash-matched scripts."""
import csv
import hashlib
import json
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory
import numpy as np

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from water import save, PRESETS
from catalog import validate
from observations import fields

notebook=ROOT.parent/"031_Emergent_Z_and_Recursive_Water"
hashes={
    "polarity_over_time.py":"9e1d8bba436fd2183424e5810baf6f2f226232eee7963f8a2403b5a10b625e5f",
    "variant_1.py":"be8950b8a150439493a214fef32aa5dcbcb1a022de94a9f318bd21118138e8c3",
    "variant_2.py":"68477c053f1d6e17da67e51845bfcf401e3a3d4bdb12578f896ce9b095a098d6"
}
for bad in (dict(seed=-1),dict(seed=2**32),dict(seed=4.5),dict(preset="other"),dict(mu=-.12)):
    try:
        validate("water",bad)
    except ValueError:
        continue
    raise AssertionError(bad)

with (notebook/"water_seed24.csv").open() as stream:
    expected={r["script"]:r for r in csv.DictReader(stream)}
for preset,settings in PRESETS.items():
    name=settings["script"]
    reference=expected[name]
    with TemporaryDirectory() as temp:
        folder=Path(temp)
        save(validate("water",dict(preset=preset,seed=24)), folder)
        info=json.loads((folder/"water.json").read_text())
        hist=np.load(folder/"angles.npy",allow_pickle=False)
        assert hist.shape==(2,settings["steps"],settings["domains"],3)
        np.testing.assert_array_equal(hist.ravel(),np.fromfile(folder/"angles.npy",dtype="<f8",offset=info["header"]))
        assert not np.array_equal(hist[0],hist[1])
        for k,record in enumerate(info["summary"]):
            theta=hist[k]
            z=np.exp(1j*theta)
            m=z.sum(-1)
            neutral=abs(m)<.3
            u=z[neutral]
            s=abs((u**3).mean(1))
            I,_=fields(u/np.sqrt(3),1)
            assert (s>.901).all() and (I.max(1)>.97762304130656).all()
            assert record["A"]==(I[:,0]>I[:,1]).sum()
            assert record["B"]==(I[:,1]>I[:,0]).sum()
            assert record["neutral"]==neutral.sum()
            assert abs(record["min_neutral_peak"]-I.max(1).min())<2e-14
            if k==0:
                for key,src in [('neutral','P_zero'),('positive','P_plus'),('negative','P_minus'),('octagonal','oct'),
                                ('hexagonal','hex'),('middle','middle'),('direct','flip_pairs_direct'),('via_neutral','flip_pairs_via_zero')]:
                    assert record[key]==int(reference[src]),key
        if "--originals" in sys.argv:
            import matplotlib
            matplotlib.use("Agg")
            import matplotlib.pyplot as plt
            from unittest.mock import patch
            script=notebook/name
            if hashlib.sha256(script.read_bytes()).hexdigest()!=hashes[name]:
                raise ValueError("Unrecognized historical script")
            np.random.seed(24)
            with patch.object(plt,"show"):
                h=runpy.run_path(str(script))
            plt.close("all")
            np.testing.assert_array_equal(hist[0],np.array(h["theta_hist"]))
            print(name, "all recorded phase angles match",flush=True)
print("Water checks passed")
