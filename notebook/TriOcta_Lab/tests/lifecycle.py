"""Check worker isolation and cancellation without touching the research run library."""
from pathlib import Path
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import lab

def wait_for_status(rid, status):
    dest=lab.folder(rid)
    for i in range(150):
        info=lab.info(dest,True)
        if info["status"] not in ("running","stopping"):
            assert info["status"]==status,info
            return dest
        time.sleep(.1)
    raise AssertionError("Worker failed to stop")

with tempfile.TemporaryDirectory(prefix="tri_cancel_") as d:
    lab.RUNS = Path(d).resolve()
    rid = lab.start("live", {"steps":5000})
    try:
        lab.start("theta",{})
    except ValueError as ex:
        assert "active" in str(ex)
    else:
        raise AssertionError("Two workers started")
    lab.stop(rid)
    path=wait_for_status(rid,"cancelled")
    assert (path/"config.json").is_file()
    other=lab.start("theta",{})
    fresh=wait_for_status(other,"complete")
    assert fresh!=path and (fresh/"summary.csv").is_file()
    assert {r["status"] for r in lab.library()}=={"complete","cancelled"}
    print("Run cancellation, isolation and subsequent run passed")
