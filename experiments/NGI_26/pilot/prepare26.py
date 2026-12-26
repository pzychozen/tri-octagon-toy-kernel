"""Read the NGI 18 recordings or create the required unmodified trajectories."""
import sys
from pathlib import Path
from multiprocessing import Pool
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'NGI_18_Encounter'))
from prepare import save

def generate(seed):
    save(Path(sys.argv[1]),seed)

if __name__=='__main__':
    folder=Path(sys.argv[1])
    folder.mkdir(parents=True,exist_ok=True)
    seeds=[175132,185132,115100,125100]+[base+i for base in (235100,245100,255100,75100,85100,95100,105100) for i in range(128)]
    if '--reuse' in sys.argv:
        seeds=[s for s in seeds if not (folder/f'{s}.bin').is_file() or (folder/f'{s}.bin').stat().st_size!=360000]
    print(len(seeds),'seeds',flush=True)
    with Pool(5) as pool:pool.map(generate,seeds)
