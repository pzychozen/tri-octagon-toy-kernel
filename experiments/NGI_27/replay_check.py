"""Reconcile the NGI 27 pilot tables without refitting. Run with Python 3."""
from collections import Counter
import csv
from pathlib import Path
from hashlib import sha256
import base64
import zlib

from pilot import clock27

ROOT = Path(__file__).resolve().parent / "pilot"


def rows(name):
    with (ROOT / (name + ".csv")).open(encoding="utf8", newline="") as f:
        return list(csv.DictReader(f))


def check(name, n, expected):
    local = rows(name + "_local")
    teacher = rows(name + "_teacher")
    assert len(local) == len(teacher) == n
    assert len({r["id"] for r in local}) == n
    for r, y in zip(local, teacher):
        assert r["id"] == y["id"] and r["propensity"] == "0.5"
        assert r["action"] in ("0", "1")
        assert (int(y["net"]) + int(r["cost"])) % 100 == 0
    if name == "learn":
        assert sum(int(r["action"]) for r in local) == 6138
        assert len({r["id"].split("_")[2] for r in local}) == 91
        return

    grade, pred = rows(name + "_grade"), rows(name + "_sealed")
    assert len(grade) == len(pred) == n
    by_seed = Counter()
    chosen = total = 0
    for r, y, g, p in zip(local, teacher, grade, pred):
        assert r["id"] == g["id"] == p["id"]
        result = g["retry" if r["action"] == "1" else "hold"]
        assert int(y["net"]) == 100 * int(result) - int(r["cost"])
        gain = int(g["retry"]) - int(g["hold"])
        delta = 100 * gain - int(g["bill"])
        assert gain == int(g["gain"]) and delta == int(g["delta"])
        if not int(g["flip"]):
            assert delta == -3
        act = int(float(p["net"]) > 0)
        chosen += act
        by_seed[g["seed"]] += act * delta
        total += delta
    net = sum(by_seed.values())
    assert (len(by_seed), chosen, net, total) == expected
    print(f"{name}: {chosen}/{n} chosen, {net/100:+.2f} vs hold, "
          f"matched random {total*chosen/(100*n):+.3f}, "
          f"without best pair {(net-max(by_seed.values()))/100:+.2f}")


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    i = clock27.SEEDS.index(275204) * clock27.N
    body = zlib.decompress(base64.b64decode((ROOT / "fresh.b64").read_bytes()))
    packed = clock27.DATA[i:i + clock27.N] + body
    assert sha256(packed).hexdigest() == "28a9c41d1c8f3f47b13308e96fdf6663b6afbfdbdbdb537592db5ff90f944399"
    check("learn", 12282, None)
    check("calendar", 2150, (91, 697, -15699, -50189))
    check("grouped", 613, (29, 189, 3162, -3917))
    check("fresh", 1437, (239, 473, 5316, 10639))
    check("repeat", 1405, (232, 463, 1852, -4186))


if __name__ == "__main__":
    main()
