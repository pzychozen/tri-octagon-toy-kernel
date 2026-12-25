"""Verify the optional Lean SIM01 fixture against the pinned engine C run."""
import sys
from pathlib import Path

import numpy as np

from check_sim02 import read


def scale(x):
    n, d = float(x).as_integer_ratio()
    if n < 0 or n >= d or 2**53 % d:
        raise ValueError("Expected a multiple of 2^(-53) in [0,1)")
    return n * (2**53 // d)


def column(values, pad):
    return ("\n" + pad).join(
        ", ".join(str(scale(x)) for x in values[i:i+8]) + ("," if i < 192 else "]")
        for i in range(0, 200, 8))


def extract(base):
    with read(base, "runs/C/states.npz",
              "693dd94699259b8d9d855c8a513b692d3f4616f6df481ec05eb0be7502134685") as r:
        if r["draws"].shape != (200, 8) or not np.all(r["draw_count"] == 8):
            raise ValueError("Unexpected draw schedule")
        if not np.array_equal(r["source_frame"], np.arange(200)) or r["bits"][0].any():
            raise ValueError("Unexpected frames or initial bits")
        return ("def gains : List ℕ := [\n  " + column(r["G"], "  ") +
                "\n\ndef tape (i : Fin 8) : List ℕ := ![\n" +
                ",\n".join("  [\n    " + column(v, "    ") for v in r["draws"].T) + "] i")


if __name__ == "__main__":
    block = extract(Path(sys.argv[1]))
    if sys.argv[2:] == ["--show"]:
        print(block)
    else:
        src = (Path(__file__).parent / "TriOctagon/SwitchTape.lean").read_text(encoding="utf-8")
        if src.split("-- BEGIN SIM01\n", 1)[1].split("\n-- END SIM01", 1)[0] != block:
            raise SystemExit("SIM01 data mismatch")
        print("Matched 200 frozen gains and 1600 ordered draws for engine C.")
