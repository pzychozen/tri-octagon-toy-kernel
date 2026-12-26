"""Prepare samples and expose the original NGI 24 forecasting routines."""
from pathlib import Path
import sys
from multiprocessing import Pool
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent.parent/'NGI_18_Encounter'))
from prepare import save
def make(i):
    save(Path(sys.argv[1]),i)
if __name__=='__main__':
    s=(root.parent.parent/'NGI_24_Influence'/'probe.mjs').read_text(encoding='utf8')
    assert "const method=" in s
    v=s.split('const method=',1)[0].replace("'./pilot/listen.mjs'","'../../NGI_24_Influence/pilot/listen.mjs'")
    (root/'forecast.mjs').write_text(v+'\nexport {pair,mod,N,coin,run,fit,pred}\n',encoding='utf8')
    path=Path(sys.argv[1])
    path.mkdir(parents=True,exist_ok=True)
    seeds=[s+i for s in (15100,25100,35100,45100,75100,85100,95100,105100,115100,125100,135100,145100) for i in range(128)]
    if '--reuse' in sys.argv:
        seeds=[s for s in seeds if not (path/f'{s}.bin').is_file() or (path/f'{s}.bin').stat().st_size!=360000]
    if seeds:
        print(f"Preparing {len(seeds)} samples",flush=True)
        with Pool(4) as pp:pp.map(make,seeds)
