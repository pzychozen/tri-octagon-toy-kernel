"""Generate three held-out sentinel cohorts and an unrelated donor pool."""
from multiprocessing import Pool
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'NGI_18_Encounter'))
from prepare import save

def make(i):
    save(Path(sys.argv[1]),i)

if __name__=='__main__':
    folder=Path(sys.argv[1])
    folder.mkdir(parents=True,exist_ok=True)
    seeds=[s+i for s in (155100,165100,175100,185100,195100,205100,215100) for i in range(128)]
    if '--reuse' in sys.argv:
        seeds=[s for s in seeds if not (folder/f'{s}.bin').is_file() or (folder/f'{s}.bin').stat().st_size!=360000]
    for a in (seeds[:256],seeds[256:]):
        with Pool(4) as pool:
            pool.map(make,a)
        print('prepared',len(a),flush=True)
