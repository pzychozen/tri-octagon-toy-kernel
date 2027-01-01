"""Check the numerical hypotheses supplied to SRGDMoving and SRGDHilbert."""
from pathlib import Path
from hashlib import sha256
import json
import re
import sys


def check(path, module):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    source = Path(path).read_bytes()
    assert sha256(source).hexdigest() == "0d1dda7e18bbdf677f2228664adc22780b9330ada96a7923ee01603fbb63508d"
    c = [tuple(map(int, z)) for z in json.loads(source)["binary_c_endpoint_numerators"]]
    low, high = (2*x for x in c[0])
    assert 0 < low <= high
    code = Path(module).read_text("utf-8")
    pairs = re.findall(r"(\d+) ≤ 1000000000000000000\*([bcdefg]) ∧ 1000000000000000000\*\2 ≤ (\d+)", code)
    assert "".join(p[1] for p in pairs) == "bcdefg"
    for j,(left,_,right) in enumerate(pairs,1):
        a,b = c[j]
        assert 0 < a <= b
        assert int(left) == a*10**18 // high
        assert int(right) == -(-b*10**18 // low)
        print(f"{left} <= 10^18 m_{j} <= {right}")
    print("All six normalized intervals match SRGDMoving.Enclosed.")


if __name__ == "__main__":
    check(*sys.argv[1:])
