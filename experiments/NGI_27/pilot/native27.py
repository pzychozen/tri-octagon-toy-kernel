"""Optional regeneration only. Pass the path to the disposable NGI checkout, then an empty sample directory."""
from multiprocessing import Pool
from pathlib import Path
import sys
root=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(root/'experiments'/'NGI_18_Encounter'))
from prepare import save
def write(i):
    save(Path(sys.argv[2]), i)
if __name__=='__main__':
    Path(sys.argv[2]).mkdir(parents=True,exist_ok=True)
    seeds=[275204,285204]+[base+i for base in [427100,437100,447100,457100] for i in range(256)]
    with Pool(5) as p:p.map(write,seeds)
