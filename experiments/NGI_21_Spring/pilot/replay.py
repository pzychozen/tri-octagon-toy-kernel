"""Independent alignment search on the first four reports from each clean sensor."""
from pathlib import Path
import csv
import json
import subprocess
import sys

here = Path(__file__).resolve().parent
data = subprocess.check_output(
    ["node", "stress.mjs", str(Path(sys.argv[1]).resolve()), "--reports"],
    cwd=here, text=True,
)
reports = {}
for line in data.splitlines():
    if line.startswith("{"):
        r = json.loads(line)
        reports.setdefault((r["seed"], r["pct"]), []).append(r)


def compatible(shift, slot, history, word):
    # Reindex by the sender's slot. Keep a single report delay for all marks.
    marks = [(i, (word >> (2*i)) & 3) for i in range(15) if (word >> (2*i)) & 3]
    for lag in range(15):
        if all(history[28-lag-((slot-lag-shift-i) % 15)] == value for i, value in marks):
            return True
    return False


def decide(observations):
    possible = set(range(15))
    assert len(observations) == 4
    for n, r in enumerate(observations, 1):
        possible = {k for k in possible if compatible(k, r["slot"], r["history"], r["word"])}
        if len(possible) == 1:
            break
    return int(len(possible) == 1), n * 34, r["ack"]


checked = 0
with (here / "per-clock.csv").open(encoding="utf8", newline="") as f:
    for row in csv.DictReader(f):
        if (row["arm"], row["policy"], row["cap"]) != ("clean", "first", "4"):
            continue
        key = int(row["seed"]), int(row["pct"])
        assert int(row["wrong"]) == 0
        assert decide(reports.pop(key)) == tuple(int(row[x]) for x in ("correct", "bits", "ack")), key
        checked += 1
assert not reports and checked == 768
print("Verified", checked, "four-report outcomes, bit costs and reply ticks.")
