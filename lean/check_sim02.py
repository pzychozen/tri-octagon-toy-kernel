"""Compare PulseCheck's input block with the pinned SIM02 state files (optional NumPy)."""
from hashlib import sha256
from pathlib import Path
import sys

import numpy as np


def read(base, file, digest):
    path = base / file
    if sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f"Wrong SIM02 input: {file}")
    return np.load(path, allow_pickle=False)


def dyadic(x):
    n, d = float(x).as_integer_ratio()
    if 2**70 % d:
        raise ValueError("Nonintegral scaled velocity")
    return n * (2**70 // d)


def extract(base):
    with read(base, "inputs/runs/C/states.npz",
              "693dd94699259b8d9d855c8a513b692d3f4616f6df481ec05eb0be7502134685") as p, \
         read(base, "runs/REPEATED/states.npz",
              "13a2b08dab2876f7610e1cd8c9811d087177f620bd492afc9275d12e629d6369") as r:
        for k in ("bits", "velocities"):
            if not np.array_equal(p[k][-1], r[k][0]):
                raise ValueError(f"State 200 mismatch for {k}")
        bits = np.concatenate([p["bits"][1:], r["bits"][1:]])
        v = r["velocities"]
        if bits.shape != (1000, 8) or v.shape != (801, 8, 3) or not np.isin(bits, (0, 1)).all():
            raise ValueError("Unexpected state layout")
        words = [sum(int(x) * 2**i for i, x in enumerate(row)) for row in bits]
        lines = []
        for c in range(5):
            lines.append(f"def block{c} : List ℕ := [")
            for j in range(0, 200, 20):
                a = 200*c+j
                end = "," if j < 180 else "]"
                lines.append("  " + ", ".join(map(str, words[a:a+20])) + end)
            lines.append("")
        lines.append("def samples (c : Fin 4) (i : Fin 8) : V × V × V := ![")
        for c in range(4):
            lines.append("  ![")
            for i in range(8):
                row = ["(" + ", ".join(str(dyadic(x)) for x in v[200*c+j, i]) + ")"
                       for j in (0, 1, 200)]
                end = "," if i < 7 else "] i" + ("," if c < 3 else "] c")
                lines.append("    (" + ", ".join(row) + ")" + end)
    return "\n".join(lines)


if __name__ == "__main__":
    block = extract(Path(sys.argv[1]))
    if sys.argv[2:] == ["--show"]:
        print(block)
    else:
        module = Path(__file__).parent / "TriOctagon/PulseCheck.lean"
        src = module.read_text(encoding="utf-8")
        if src.split("-- BEGIN SIM02\n", 1)[1].split("\n-- END SIM02", 1)[0] != block:
            raise SystemExit("SIM02 data mismatch")
        print("Matched 1000 signed-state words and 96 velocity vectors in PulseCheck.")
