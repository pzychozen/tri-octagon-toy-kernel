"""Compile and audit the geometry proofs against a prebuilt TriOctagon kernel."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent
MODULES = BASE / "modules"
PIN = "ee879ec9dbc5340970da043fd2c002f640454e80"
TOTAL = 776


def kernel_dir(explicit):
    for p in ([explicit.resolve()] if explicit else BASE.parents):
        if (p / "lean/lakefile.toml").is_file() and (p / "lean/TriOctagon").is_dir():
            return p / "lean"
    raise SystemExit("Use --kernel PATH to specify the tri-octagon-toy-kernel repository.")


def source(path):
    # Normalize line endings for both LF and CRLF checkouts.
    return path.read_bytes().replace(b"\r\n", b"\n")


def guard(lean):
    for name, root in (("kernel", lean), ("modules", MODULES)):
        pins = json.loads((BASE / (name + ".json")).read_text(encoding="utf-8"))
        if name == "modules" and set(pins) != {p.name for p in MODULES.glob("*.lean")}:
            raise SystemExit("Unexpected module list. Restore the distributed proof modules.")
        for path, expected in pins.items():
            p = root / path
            if not p.is_file() or sha256(source(p)).hexdigest() != expected:
                raise SystemExit(f"Source mismatch for {name}/{path}. Kernel baseline {PIN}.")
        print(f"{name} source checks passed for {len(pins)} files", flush=True)


def imports(text):
    return set(re.findall(r"^(?:(?:public|meta|private) )*import +([\w.]+)", text, re.M))


def audit_code(modules):
    targets = []
    total = 0
    for name, body in modules.items():
        namespace, = set(re.findall(r"^namespace (\S+)", body, re.M))
        count = len(re.findall(r"^theorem (\S+)", body, re.M))
        total += count
        targets.append(f"(`{name},`{namespace},{count})")
    if total != TOTAL:
        raise SystemExit(f"Expected {TOTAL} named theorems, found {total}.")
    header = ["import Lean"] + ["import " + name for name in modules]
    return "\n".join(header) + """
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let expected : List (Name × Name × Nat) := [""" + ", ".join(targets) + """]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut total : Nat := 0
  for (mod, ns, want) in expected do
    let mut count : Nat := 0
    for (name, info) in env.constants do
      let some idx := env.getModuleIdxFor? name | continue
      if env.header.moduleNames[idx.toNat]! != mod then continue
      if let .axiomInfo _ := info then throwError "unexpected axiom {name}"
      for ax in ← collectAxioms name do
        unless allowed.contains ax do throwError "{name} depends on {ax}"
      if info.isTheorem && (name.getPrefix == ns || name.getPrefix == ns ++ `Data) &&
          !name.isInternal && !([ns ++ `Data.hx, ns ++ `Data.fx, ns ++ `Data.cover].contains name) then
        count := count + 1
    if count != want then throwError "{mod} expected {want}, found {count}"
    IO.println s!"{mod} verified {count} named theorems"
    total := total + count
  IO.println s!"{total} named theorems. Only propext, Classical.choice and Quot.sound allowed."
"""


def verify(lean, build, jobs):
    modules = {p.stem: source(p).decode("utf-8") for p in sorted(MODULES.glob("*.lean"))}
    audit = build / "GeometryAudit.lean"
    audit.write_text(audit_code(modules), encoding="utf-8")
    deps = {name: imports(text) for name, text in modules.items()}
    direct = {d for names in deps.values() for d in names if d.startswith("TriOctagon.")}
    missing = sorted(d for d in direct
                     if not (lean / ".lake/build/lib/lean" / (d.replace(".", "/") + ".olean")).is_file())
    if missing:
        raise SystemExit("In the kernel lean/ directory, first run lake build " + " ".join(missing))
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["LEAN_PATH"] = str(build) + os.pathsep + subprocess.check_output(
        ["lake", "env", sys.executable, "-c", "import os;print(os.environ['LEAN_PATH'])"],
        cwd=lean, env=env, encoding="utf-8").strip()
    subprocess.run(["lean", "--version"], cwd=lean, env=env, check=True)

    def check(file, *extra):
        print("Checking", file.stem, flush=True)
        subprocess.run(["lean", "-R", str(file.parent), "-DautoImplicit=false",
                        "-DwarningAsError=true", *extra, str(file)], cwd=lean, env=env, check=True)

    graph = TopologicalSorter({k: deps[k] & modules.keys() for k in modules})
    graph.prepare()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        active = {}
        while graph.is_active():
            for name in graph.get_ready():
                task = pool.submit(check, MODULES / (name + ".lean"), "-o", str(build / (name + ".olean")))
                active[task] = name
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for task in finished:
                task.result()
                graph.done(active.pop(task))
    check(audit)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", type=Path, help="kernel repository root (auto-detected in-tree)")
    parser.add_argument("--jobs", type=int, default=2, help="concurrent Lean processes (default 2)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    lean = kernel_dir(args.kernel)
    guard(lean)
    with tempfile.TemporaryDirectory(prefix="geometry-lean-") as build:
        verify(lean, Path(build), args.jobs)


if __name__ == "__main__":
    main()
