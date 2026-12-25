"""Construct each legacy figure in isolation, draw it off-screen and close it."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
from catalog import TOOLS

if len(sys.argv) == 1:
    for key in ("classic","classic_live","classic_lab","torus"):
        with tempfile.TemporaryDirectory(prefix="tri_windows_") as td:
            subprocess.run([sys.executable,"-B",str(Path(__file__).resolve()),key],
                           cwd=td, check=True, timeout=90)
else:
    import tkinter
    os.environ["MPLBACKEND"] = "Agg"
    import matplotlib.pyplot as plt
    from worker import invoke
    from unittest.mock import patch
    key = sys.argv[1]
    def check(*args,**kwargs):
        figs=plt.get_fignums()
        assert figs
        for n in figs:
            plt.figure(n).canvas.draw()
        print(key, "OK", len(figs), "window(s)")
        plt.close("all")
    with patch.object(plt, "show", side_effect=check) as show:
        invoke(TOOLS[key]["script"])
        assert show.called
