"""Generate the additional 128 trajectories using the original configuration."""
from multiprocessing import Pool
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/'NGI_18_Encounter'))
from prepare import save

def one(seed):
    save(Path(sys.argv[1]),seed)

if __name__=='__main__':
    Path(sys.argv[1]).mkdir(parents=True,exist_ok=True)
    seeds=list(range(25100,25228))
    if '--all' in sys.argv:
        seeds+=[24,3101,*range(15100,15228)]
    with Pool(4) as p:
        for i,_ in enumerate(p.imap(one,seeds)):
            if i%32==31:print(i+1,flush=True)
