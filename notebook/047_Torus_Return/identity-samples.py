"""Independent Lab preparations for the optional return recognition test.

Output on stdout. No change to the saved run, native kernel or parameters.
Use the same interpreter as TriOcta Lab.
"""
from pathlib import Path
import json
import sys
import numpy as np

lab = Path(__file__).resolve().parents[1] / 'TriOcta_Lab'
sys.path.insert(0, str(lab))
from experiment import trajectory

reference = json.loads((lab/'runs/20261224-221506-46baac/result.json').read_text(encoding='utf8'))
# Keep launches far enough from the origin to provide a stale signal from
# 12 steps earlier. Follow the same launch through all delays.
delays = [1, 5, 6, 12, 15, 24, 30, 60, 120, 180, 360, 720, 4096]
starts = [i+12 for i in range(0, 256, 4)] + [512+5*i for i in range(64)] + [3200+5*i for i in range(64)]
ticks = sorted({i+d for i in starts for d in delays+[0, -12] if i+d < 5000})
print(json.dumps(dict(starts=starts, delays=delays, ticks=ticks)))
for seed in [24, *range(1100, 1132), *range(2100, 2196)]:
    omega = trajectory(dict(reference['params'], seed=seed))['Omega'][ticks]
    assert np.all(np.isfinite(omega))
    output = {f'mag{i}':np.abs(omega[:, i]).tolist() for i in range(3)}
    output.update({f'arg{i}':np.angle(omega[:, i]).tolist() for i in range(3)})
    print(json.dumps(output, separators=(',', ':'), allow_nan=False))
