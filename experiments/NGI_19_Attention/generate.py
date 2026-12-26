"""Create only fresh preparations, using the original Lab trajectory function."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'NGI_18_Encounter'))
from prepare import save

directory = Path(sys.argv[1])
directory.mkdir(parents=True, exist_ok=True)
basic = [8166, 8167, *range(8110,8166), *range(8168,8238), *range(9100,9228)]
if '--identity' in sys.argv:
    for seed in range(14100,14228):
        save(directory,seed)
    sys.exit(0)
if '--repeat' in sys.argv:
    for seed in range(12100,12228):
        save(directory,seed)
    sys.exit(0)
for seed in (range(10100,10228) if '--final' in sys.argv else basic):
    save(directory, seed)
