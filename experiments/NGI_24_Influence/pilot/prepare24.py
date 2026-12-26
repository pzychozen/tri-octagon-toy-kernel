"""Generate missing pilot inputs with the original NGI 18 read-only replay."""
from multiprocessing import Pool
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'NGI_18_Encounter'))
from prepare import save


def make(seed):
    save(Path(sys.argv[1]), seed)


if __name__ == '__main__':
    folder = Path(sys.argv[1])
    folder.mkdir(parents=True, exist_ok=True)
    seeds = [base+i for base in (15100, 25100, 35100, 45100, 55100, 65100) for i in range(128)]
    if '--reuse' in sys.argv:
        seeds = [s for s in seeds if not (folder / f'{s}.bin').is_file()
                 or (folder / f'{s}.bin').stat().st_size != 5000*9*8]
    if seeds:
        print(f'Preparing {len(seeds)} samples', flush=True)
        with Pool(4) as pool:
            pool.map(make, seeds)
