"""Optional record audit against trioctagon-physics at 83a7c0f. Read-only."""
import argparse
from collections import Counter
from fractions import Fraction
from math import ceil, floor
import hashlib
import json
from pathlib import Path
import re


# The values are Git blob identities. No .git directory or executing source required.
BLOBS = {
    "branch": (
        "papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/evidence/branch/submitted/data/CONNECTION_CERTIFICATE.json",
        "4ae65a1cc6290ec0aec72481e2a5f41efd07dcf7",
    ),
    "copies": (
        "SRG_REDISCOVERY/PAPERS/SRG_BAND_AND_LOCAL_FUSION_SIM06_SIM07/publication/v0.1-R1/EVIDENCE_COPY_MANIFEST.json",
        "f9dd1774fd16e4ad8f45b2cb53e628a058d3a895",
    ),
    "closing": (
        "SRG_REDISCOVERY/PAPERS/SRG_BAND_AND_LOCAL_FUSION_SIM06_SIM07/publication/v0.1-R1/closing_sections.tex",
        "8e44aa48e42ac730b77f8652164312f42bd6c4df",
    ),
    "srg": (
        "SRG_REDISCOVERY/PAPERS/SRG_ORIGINS_FROM_GEOMETRY_TO_RECURSION/publication/v0.1.1/manuscript/SRG_ORIGINS_v0.1.1.tex",
        "137480c7d2492a95a783767b520b6dc223f81f1a",
    ),
    "ledger": (
        "kernel_physics/K0_KERNEL_DEFINITION_LEDGER_v0.1.md",
        "eed17143909de6284b098764c60a76b65d306cef",
    ),
    "origins": (
        "papers/GEOMETRIC_ORIGINS_AND_NORMALIZATION/publication/v0.2/history.tex",
        "6d0859442e3bd6e9da86d1c09fe188a27cef6641",
    ),
    "physical": (
        "papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/06_observation.tex",
        "c4f9f2dffd22685d09b0c5104fa6482d32374d5c",
    ),
    "atlas": (
        "research/mathematical_atlas/completeness/v0.2/TRIOCTAGON_CURRENT_KERNEL_ATLAS_CROSSWALK_v0.2.json",
        "dd45a81636861ec885701d4208f9f1b5fd2a33fa",
    ),
    "results": (
        "research/mathematical_atlas/completeness/v0.2/TRIOCTAGON_CURRENT_KERNEL_COMPLETENESS_RESULTS_v0.2.json",
        "827f1e5d152387ed42fade2748bc99eb3e27cb63",
    ),
    "review": (
        "research/mathematical_atlas/completeness/v0.2/TRIOCTAGON_CURRENT_KERNEL_MATHEMATICAL_COMPLETENESS_REVIEW_v0.2.md",
        "f4cf9d1d487392fcfcb0c038db557b412fb4cd44",
    ),
}
CLASS = {
    "CORE": "core",
    "OPTIONAL": "optional",
    "HISTORICAL": "historical",
    "RESEARCH_ONLY": "research",
    "OPEN": "unresolved"
}
KIND = {
    "DIRECTLY_REDERIVED": "direct",
    "DERIVED_AS_PART_OF_LARGER_ENTRY": "embedded",
    "BOUNDARY_ONLY": "boundary",
    "PAPER_PROOF_OWNER_RETAINED": "paper",
    "SOFTWARE_ONLY_NOT_MATHEMATICAL_OWNER": "software",
    "HISTORICAL_LITERAL_ONLY": "literal",
    "OPEN_BY_DEFINITION": "byDefinition",
    "MISSING_MATHEMATICAL_COVERAGE": "missing"
}
DEPTH = {
    "FULL": "full",
    "SUFFICIENT": "sufficient",
    "NOT_APPLICABLE": "na"
}


def require(ok, label):
    if not ok:
        raise SystemExit(f"Record mismatch at {label}")


def variants(data):
    yield data
    if b"\r\n" in data:
        yield data.replace(b"\r\n", b"\n")


def record(root, name):
    path, oid = BLOBS[name]
    for data in variants((root / path).read_bytes()):
        header = f"blob {len(data)}\0".encode()
        if hashlib.sha1(header + data, usedforsecurity=False).hexdigest() == oid:
            return data.decode("utf-8-sig")
    raise SystemExit(f"Source differs from pinned blob at {path}")


def review(x, checks):
    """Match the finite inputs to AtlasReview against both frozen JSON records."""
    lean = (Path(__file__).with_name("TriOctagon") / "AtlasReview.lean").read_text(encoding="utf-8")

    def key(i):
        return f'("{i[0]}",{int(i[1:])})'

    def literal(value):
        return json.dumps(value, ensure_ascii=False, separators=(",", ":"))

    def declaration(name, rows, sep=",\n   "):
        match = re.search(rf"^def {name} : .*? :=\s*(.*?)(?=\n\S|\n\n|\Z)", lean, re.M | re.S)
        require(match and match[1] == "[" + sep.join(rows) + "]", f"AtlasReview.{name}")

    declaration("registry", map(literal, x["artifacts"]))
    declaration("changes", map(key, x["closure_reassessments"]), ",")
    declaration("revision", (
        f'⟨{key(r["LEDGER_ID"])}, {literal(r["prior_row_preserved"])}, '
        f'{literal(r["contradiction_found"])}, {literal(r["coverage_review"])},\n'
        f'     {literal(r["evidence_artifacts"])}⟩'
        for r in x["row_revalidations"]
    ))

    def item(c):
        m = re.fullmatch(r"row ([A-Z]\d\d) frozen identity, evidence and reassessment", c["name"])
        entry = f".row {key(m[1])}" if m else f'.other {literal(c["name"])}'
        return f'({entry}, {literal(c["passed"])})'

    declaration("receipt", map(item, checks["checks"]))
    *head, last = x["runtime_caveat_register"]
    fields = ("entry", "status", "caveat_status", "investigated_in_v02")
    declaration("caveats", ("(" + ", ".join(literal(r[k]) for k in fields) + ")" for r in head))
    pair = f'({literal(last["status"])}, {literal(last["clears_prior_caveats"])})'
    require(last["entry"] == "SUPPLEMENT_F" and
            f"def supplement : String × Bool := {pair}" in lean.splitlines(), "AtlasReview.supplement")


def census(text):
    x = json.loads(text["atlas"])
    rows = x["ledger_rows"]
    ledger = [(m[1], m[2]) for m in re.finditer(
        r"^\| ([A-Z]\d\d) [^|]*\|[^|]*/\s*(\w+)\s*\|", text["ledger"], re.M)]
    require(len(ledger) == 75 and len(set(k for k, _ in ledger)) == 75, "K0 IDs")
    require(sorted(ledger) == sorted((r["LEDGER_ID"], r["CLASS"]) for r in rows), "K0 classes")
    source = Path(__file__).with_name("TriOctagon") / "AtlasCensus.lean"
    tuples = re.findall(
        r'^  ⟨\("([A-Z])", (\d+)\), \.(\w+), \.(\w+), \.(\w+)⟩',
        source.read_text(encoding="utf-8"), re.M)
    expected = [(i[0], str(int(i[1:])), CLASS[r["CLASS"]], KIND[r["COVERAGE_KIND"]],
                 DEPTH[r["DEPTH"]]) for r in rows for i in [r["LEDGER_ID"]]]
    require(tuples == expected, "exact Lean input rows")
    for col, field in [("CLASS", "class_counts"), ("COVERAGE_KIND", "coverage_counts")]:
        require(Counter(r[col] for r in rows) == Counter(x[field]), field)
    rev = x["row_revalidations"]
    require(sorted(r["LEDGER_ID"] for r in rev) == sorted(k for k, _ in ledger)
            and all(r["contradiction_found"] is False for r in rev), "revalidation")
    revised = {r["LEDGER_ID"] for r in rev if r["prior_row_preserved"] is False}
    require(revised == set(x["closure_reassessments"]) ==
            set("A07 A08 A09 F02 F03 F04 F05 F06".split()), "reassessments")
    caveats = x["runtime_caveat_register"]
    require({r["entry"] for r in caveats if r.get("caveat_status") == "OPEN_RUNTIME_CAVEAT"
             and r["investigated_in_v02"] is False} == {"07", "08"}
            and any(r.get("clears_prior_caveats") is False and r["entry"] == "SUPPLEMENT_F"
                    for r in caveats), "runtime caveats")
    checks = json.loads(text["results"])
    review(x, checks)
    require(len(checks["checks"]) == checks["checks_passed"] == checks["checks_total"] == 138
            and all(c["passed"] is True for c in checks["checks"]), "saved receipt")
    print("ATLAS-01   75 rows, 67 preserved + 8 reassessed. 138 recorded passes. 07/08 caveats open.")


def volume(root, text):
    base = (root / BLOBS["copies"][0]).parent.resolve()
    copies = json.loads(text["copies"])["copies"]
    require(len({r["path"] for r in copies}) == len(copies), "copy paths")
    require(Counter(r["parent_key"] for r in copies) == {"S6": 38, "S7C": 45, "S7R": 75},
            "evidence groups")
    for r in copies:
        path = (base / r["path"]).resolve()
        require(path.is_relative_to(base), "copy location")
        require(any(len(d) == r["bytes"] and hashlib.sha256(d).hexdigest() == r["sha256"]
                    for d in variants(path.read_bytes())), r["path"])
    print("VOL-III-03 158 evidence copies match their recorded lengths and SHA-256 digests.")


def branch_certificate(text):
    """Check directed rounding from the archived rational intervals to Lean literals."""
    source = json.loads(text["branch"])
    lean = (Path(__file__).with_name("TriOctagon") / "ABCRecords.lean").read_text(encoding="utf-8")
    radii = [Fraction(v, 10000) for v in (5, 5, 6, 10, 1)]

    def integers(line):
        return [int(x) for x in re.findall(r"-?\d+", line)]

    def center(patch):
        terms = [Fraction(x)*3*10**20/r for x, r in zip(patch["center"], radii, strict=True)]
        require(all(x.denominator == 1 for x in terms), "ABC center denominator")
        return [int(x) for x in terms]

    def outward(bounds, unit=1):
        low, high = map(Fraction, bounds)
        require(low <= high, "ABC endpoint order")
        return floor(low*unit*10**18), ceil(high*unit*10**18)

    rows = re.findall(r"⟨(.*?)⟩", lean, re.S)
    require(len(rows) == len(source["patches"]) == 128, "ABC patch count")
    for i, (line, p) in enumerate(zip(rows, source["patches"], strict=True)):
        require(list(map(Fraction, p["mu"])) == [Fraction(i, 25600), Fraction(i+1, 25600)]
                and list(map(Fraction, p["radii"])) == radii, f"ABC domain {i}")
        values = center(p)
        values.extend(floor(Fraction(x)*10**19/radii[j]) for j, row in enumerate(p["A"]) for x in row)
        values.extend(v for row in p["state_derivative"] for j, bounds in enumerate(row)
                      for v in outward(bounds, radii[j]))
        values.extend(v for key in ("center_residual", "parameter_derivative")
                      for bounds in p[key] for v in outward(bounds))
        require(len(values) == 100 and integers(line) == values, f"ABC patch {i}")
    for key in ("onset", "endpoint"):
        residual = [v for bounds in source[key]["center_residual"] for v in outward(bounds)]
        for name, goal in (("Target", center(source[key])), ("Residual", residual)):
            lines = [line for line in lean.splitlines() if line.startswith(f"def {key}{name} ")]
            require(len(lines) == 1 and integers(lines[0]) == goal, f"ABC {key} {name}")
    print("ABC-01     12,830 integers match the 128 patches and two refinements.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    text = {name: record(args.source, name) for name in BLOBS}
    branch_certificate(text)
    census(text)
    volume(args.source, text)
    markers = {
        "origins": ["retrospective account", "recollection in editorial prose"],
        "srg": ["Evidence conventions and chronology", "unresolved specification",
                "precise operator lineage", "moving particles"],
        "closing": ["SIM06 and SIM07 are complete within accepted scopes",
                    "runtime environments remain unrecovered", "R3 material retains review status",
                    "field-merger study is deferred"],
        "physical": ["Independent mass, moment or work measurements",
                     "physical identification of the store, clock and apparatus remains open"],
        "review": ["Windows access-violation stderr"],
    }
    for key, fragments in markers.items():
        for fragment in fragments:
            require(fragment in " ".join(text[key].split()), f"{key} marker {fragment}")
    print(f"{len(BLOBS)} source blobs and scope markers checked. No source simulation or review rerun.")


if __name__ == "__main__":
    main()
