"""Generate read-only native 047 replays into a disposable directory. Conda environment torment."""
import json
import sys
from pathlib import Path
import numpy as np

study = Path(__file__).resolve().parent
lab = study.parents[1] / 'notebook' / 'TriOcta_Lab'
sys.path.insert(0, str(lab))
from experiment import trajectory

ref = json.loads((lab / 'runs/20261224-221506-46baac/result.json').read_text(encoding='utf8'))

def save(folder, seed, g=None):
    p = dict(ref['params'], seed=seed)
    if g is not None:
        p['g'] = g
    h = trajectory(p)
    w = h['Omega']
    values = np.column_stack([np.abs(w), np.angle(w), h['Z_vec']]).astype('<f8')
    assert values.shape == (5000, 9)
    if seed == 24:
        for i, key in enumerate(('mag', 'arg', 'Z_vec')):
            for j in range(3):
                np.testing.assert_allclose(values[:, 3*i+j], ref['series'][key+str(j)], atol=1e-10, rtol=1e-10)
    values.tofile(folder / f'{seed}.bin')

if __name__ == '__main__':
    target = Path(sys.argv[1])
    target.mkdir(parents=True, exist_ok=True)
    if '--replicate' in sys.argv:
        for seed in range(6100, 6228):
            save(target, seed, None if seed < 6164 else 0.6600)
        sys.exit(0)
    for i, seed in enumerate([24, *range(3100, 3132), *range(4100, 4292)]):
        save(target, seed)
        if not i%32:
            print(i+1, seed, flush=True)
