"""Read-only verification of the public documentary evidence for GM06:C24."""

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

EDITION = Path("papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1")
MANIFEST_SHA256 = "9d215af19a88db55af68a27084b8c253dc90270701e170d2d430388ed8ee7f5e"
PRIMARY_REVISION = "ca22652dc000ca2b16419c1af4167918eab1ae94"
CONTEXT_REVISION = "01841cac667cc0967de932aaeec0e74632f80e40"
BLOB_ROOT = "https://github.com/pzychozen/trioctagon-physics/blob/"


class Mismatch(Exception):
    """Only fixed diagnostic strings or names from the pinned manifest."""


def require(ok, message):
    if not ok:
        raise Mismatch(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def archived(root, name, digest):
    """Prefer exact bytes. Permit Git text checkout expansion only on a hash match."""
    path = (root / name).resolve()
    require(root in path.parents and path.is_file(), f"missing or outside checkout: {name}")
    data = path.read_bytes()
    if sha(data) == digest:
        return data
    if path.suffix.lower() not in {".pdf", ".png"} and b"\0" not in data:
        lf = data.replace(b"\r\n", b"\n")
        if sha(lf) == digest:
            return lf
    raise Mismatch(f"SHA-256 mismatch: {name}")


def records(tree):
    root = (tree / EDITION).resolve()
    require(tree in root.parents, "edition outside checkout")
    raw = archived(root, "PUBLICATION_MANIFEST.json", MANIFEST_SHA256)
    entries = json.loads(raw)["files"]
    data = {}
    for entry in entries:
        name = entry["path"]
        require(name not in data, "duplicate manifest entry")
        data[name] = archived(root, name, entry["sha256"])
        require(len(data[name]) == entry["bytes"], f"size mismatch: {name}")
    require(len(data) == 209, "publication manifest count")
    selection = json.loads(data["SCIENTIFIC_SOURCE_SELECTION.json"])["files"]
    subset = {name for name in data if name.startswith(("evidence/", "sources/"))}
    require(len(selection) == len(subset) == 128 and {e["path"] for e in selection} == subset,
            "selected evidence coverage")
    for e in selection:
        b = data[e["path"]]
        require(e["accepted_source"] == e["path"] and len(b) == e["bytes"]
                and sha(b) == e["sha256"], "selection identity")
    return data


def primary(tree, data):
    receipt = json.loads(data["SOURCE_VERIFICATION.json"])
    require(receipt["reference_commit"] == PRIMARY_REVISION, "source revision")
    urls = {}
    for source in receipt["sources"]:
        name, origin = source["saved_as"], source["path"]
        require(name not in urls, "duplicate flat source")
        b = data[name]
        require(sha(b) == source["sha256"] and len(b) == source["bytes"], name)
        blob = b"blob " + str(len(b)).encode("ascii") + b"\0" + b
        require(hashlib.sha1(blob).hexdigest() == source["git_blob"], f"blob ID: {name}")
        require(archived(tree, origin, source["sha256"]) == b, f"primary copy: {name}")
        urls[name] = BLOB_ROOT + PRIMARY_REVISION + "/" + origin
        require(urls[name] == source["url"], f"source URL: {name}")
    require(len(urls) == 24 and set(urls) == {p for p in data if p.startswith("sources/")},
            "flat primary source coverage")
    lines = {p: data[p].decode("utf-8").splitlines() for p in urls}
    index = {}
    for loc in json.loads(data["PRIMARY_LOCATORS.json"]):
        p, label, line = loc["source"], loc["label"], loc["line"]
        require(1 <= line <= len(lines[p]) and rf"\label{{{label}}}" in lines[p][line - 1],
                f"primary label: {label}")
        require(loc["url"] == f"{urls[p]}#L{line}" and (p, label) not in index,
                f"primary locator: {label}")
        index[p, label] = loc
    require(len(index) == 390, "primary locator count")
    return index


def navigation(data, index):
    cross = json.loads(data["CLAIM_SOURCE_CROSSWALK.json"])
    build = json.loads(data["BUILD_RECORD.json"])
    doc = json.loads(data["DOCUMENT_VERIFICATION.json"])
    require(sha(data[build["pdf"]]) == build["pdf_sha256"] == doc["pdf_sha256"]
            == cross["pdf_sha256"], "published PDF")
    require(all(sha(data[p]) == h for p, h in build["sources"].items()), "build source hashes")
    tex = {p: b.decode("utf-8").splitlines() for p, b in data.items()
           if p.startswith("manuscript/") and p.endswith(".tex")}
    labels = [(label, path, n) for path, lines in tex.items()
              for n, line in enumerate(lines, 1) for label in re.findall(r"\\label\{([^}]+)\}", line)]
    aux = re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{(\d+)\}",
                     data["build/tex/main.aux"].decode("utf-8"))
    claims = cross["claims"]
    require([c["id"] for c in claims] == [f"C{i:02}" for i in range(1, 25)], "claim IDs")
    marked = [m for c in claims for m in c["manuscript"]]
    require(len(marked) == len({m["label"] for m in marked}) == doc["labels"] == 81,
            "manuscript label count")
    require(sorted(labels) == sorted((m["label"], m["file"], m["line"]) for m in marked),
            "crosswalk manuscript lines")
    require(sorted(aux) == sorted((m["label"], m["number"], str(m["page"])) for m in marked),
            "saved TeX numbers and pages")
    require([m["label"] for m in claims[-1]["manuscript"]] == ["app:evidence", "tab:crosswalk"]
            and claims[-1]["primary"] == [], "C24 provenance pointers")
    markdown = data["CLAIM_SOURCE_CROSSWALK.md"].decode("utf-8").splitlines()
    for c in claims:
        row = [s for s in markdown if s.startswith(f'| {c["id"]} |')]
        require(len(row) == 1 and re.findall(r"\]\(([^)]+)\)", row[0])
                == [e["file"] for e in c["evidence"]], f'Markdown links: {c["id"]}')
        for e in c["evidence"]:
            b = data[e["file"]]
            require(sha(b) == e["sha256"], f'evidence hash: {c["id"]}')
            if e["line"] is not None:
                lines = b.decode("utf-8").splitlines()
                line = e["line"]
                require(1 <= line <= len(lines) and lines[line - 1].strip(),
                        f'evidence line: {c["id"]}')
        for p in c["primary"]:
            require(index[p["source"], p["label"]] == p, f'primary link: {c["id"]}')
    evidence = [e for c in claims for e in c["evidence"]]
    require(len(evidence) == 48 and sum(e["line"] is not None for e in evidence) == 43
            and sum(len(c["primary"]) for c in claims) == 52, "reference counts")


def saved_evidence(data):
    base = "evidence/GM01_GM03_published/"
    receipt = json.loads(data[base + "PUBLICATION_RECEIPT.json"])
    pdf = data[base + "GM01_GM03_COMBINED_PAPER_v0.1.pdf"]
    require(receipt["commit"] == CONTEXT_REVISION and receipt["parent"] == PRIMARY_REVISION
            and receipt["pdf_sha256"] == sha(pdf) and receipt["pdf_bytes"] == len(pdf),
            "contextual GM01-GM03 PDF and receipt")
    gm06 = "evidence/GM06/"
    gm05 = gm06 + "inputs/GM05_reviewed/"
    gm04 = gm05 + "inputs/GM04_accepted/"
    for path, count in [(gm04, 78), (gm05, 62), (gm06, 59)]:
        report = json.loads(data[path + "CHECK_RESULTS.json"])
        require(report["status"] == "PASS" and report["checks"] == len(report["results"]) == count
                and all(r["passed"] is True for r in report["results"]), "saved check groups")
    assertions = re.findall(rb"(?m)^assert is_zero\(", data[gm05 + "GM05_REVIEW_CONTROLS.py"])
    require(len(assertions) == 6 and b"six additional exact controls" in
            data[gm05 + "GM05_GPT_REVIEW.md"], "review controls and written record")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path, metavar="PATH_TO_PINNED_TREE")
    try:
        tree = parser.parse_args().tree.resolve()
        data = records(tree)
        navigation(data, primary(tree, data))
        saved_evidence(data)
    except Mismatch as exc:
        print(f"FAIL GM06:C24 documentary check: {exc}", file=sys.stderr)
        return 1
    except (OSError, ValueError, KeyError, TypeError, RuntimeError):
        print("FAIL GM06:C24 unreadable or incompatible records", file=sys.stderr)
        return 1
    print("PASS GM06:C24 documentary check only")
    print("209 manifest entries, 128 selected files, 24 primary identities, 390 locators")
    print("24 crosswalk rows, 81 labels, 48 evidence links, 52 primary references")
    print("GM01-GM03 PDF receipt and saved GM04-GM06 records match. No suites rerun.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
