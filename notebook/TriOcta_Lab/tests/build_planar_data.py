"""Pack the March 12 checkpoint table. Source paths and empty fields stay out of the lab."""
import csv
import hashlib
import io
import json
import math
from pathlib import Path
from zipfile import ZipFile

LAB = Path(__file__).resolve().parents[1]
SOURCE = LAB.parent / "041_Dual_Planar_Instability" / "originals" / "analysis.zip"
SHA = "48b9c84013b2689eb0b1fb3d1c26d34cd76572cf8d69eb91bd0cc651f144939b"
fields = ["E_tr_0"] + [f"{key}_{t}" for key in
          ("E_tr", "Tr_rms", "CTT_rms", "CTT_max", "SpecPeak_tr", "H_tr") for t in (50, 100)] + ["logEtr100"]
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest() == SHA
with ZipFile(SOURCE) as archive:
    raw = archive.read("summary_per_run.csv").decode("utf8")
data = []
for row in csv.DictReader(io.StringIO(raw)):
    assert row["missing_flag"] == "0"
    data.append([round(math.degrees(float(row["theta"]))), float(row["alpha"]), int(row["seed"]),
                 row["regime"], *(float(row[k]) for k in fields)])
data.sort()
assert [r[:3] for r in data] == [[a, (2+3*i)/100, s] for a in (0,45,90) for i in range(8) for s in range(1,101)]
packed = dict(source=SHA, columns=["degrees","alpha","seed","regime",*fields],rows=data)
(LAB/"data"/"dual_planes.json").write_text(json.dumps(packed,allow_nan=False,separators=(",",":")),encoding="utf8")
print(len(data), "runs verified and packed")
