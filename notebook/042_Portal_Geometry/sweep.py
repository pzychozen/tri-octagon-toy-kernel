"""Replay the 3 historical slices. Preserve originals, including their correlation fallback."""
import csv
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
source = ROOT / "originals" / "stability_map(1).py"
code = source.read_text(encoding="utf8")
# Python 3.11 rejects backslashes in f-string expressions, even in these 3 table headings.
for label in (r"tk\\damp", r"α\\tk", r"mk\\tk"):
    old = "f\"{'" + label + "':>10}\""
    assert code.count(old) == 1
    code = code.replace(old, "'" + label + "'.rjust(10)")
# Record the exact branch taken by the original classifier, without changing its output.
needle = "    late_energy = ce[-L:].mean()"
assert code.count(needle) == 1
code = code.replace(needle, """    audit[(alpha,tk,mk,damp)] = dict(
        std_A=np.std(Aj[-L:]), std_B=np.std(Bj[-L:]),
        fallback=bool(np.std(Aj[-L:]) <= 1e-12),
        peak_residual=np.max(np.abs(Aj+Bj)),
        sign_ok_all=bool(np.all((Aj>0) & (Bj<0))))
""" + needle)
scope = {"audit": {}}
exec(compile(code, str(source), "exec"), scope)
unique = {}
rows = []
for i, mapping in enumerate((
    lambda tk,damp: (.03,tk,.1,damp),
    lambda alpha,tk: (alpha,tk,.1,.8),
    lambda mk,tk: (.03,tk,mk,.8)), 1):
    for pos, (category, measurements) in scope[f"results_{i}"].items():
        key = mapping(*pos)
        record = dict(zip(("alpha","throat_k","mutual_k","damping"), key),
                      regime=category, **measurements, **scope["audit"][key])
        assert unique.setdefault(key, record) == record
        rows.append(dict(slice=i, **record))
assert len(rows) == 105 and len(unique) == 91
for name, table in (("sweep_slots", rows), ("sweep_unique", list(unique.values()))):
    with (ROOT / f"{name}.csv").open("w", encoding="utf8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=table[0])
        w.writeheader()
        w.writerows(table)
    print(name, Counter(r["regime"] for r in table), "fallback", sum(r["fallback"] for r in table),
          "opposed", sum(r["sign_ok_all"] for r in table))
print("Outside STABLE", [k for k,v in unique.items() if v["regime"] != "STABLE"])
print("largest cancellation residual", max(v["peak_residual"] for v in unique.values()))
