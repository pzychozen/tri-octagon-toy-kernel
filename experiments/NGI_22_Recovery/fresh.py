"""Prepare a third cohort with the same configuration and new seeds."""
from multiprocessing import Pool
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'NGI_18_Encounter'))
from prepare import save

def make(seed):
    save(Path(sys.argv[1]),seed)

if __name__ == '__main__':
    Path(sys.argv[1]).mkdir(parents=True,exist_ok=True)
    with Pool(4) as pool:
        pool.map(make,range(35100,35228))
