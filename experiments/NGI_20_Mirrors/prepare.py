"""New NGI20 preparations in the same binary layout as NGI19."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'NGI_18_Encounter'))
from prepare import save
folder = Path(sys.argv[1])
folder.mkdir(parents=True,exist_ok=True)
for seed in range(15100,15228):
    save(folder,seed)
print("128 new preparations")
