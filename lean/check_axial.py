"""Optional, read-only AX01/02 bridge to trioctagon-physics 83a7c0f5.
No source from that checkout is executed. See AXIAL_PROGRAM.md for scope.
"""
import argparse
import ast
from fractions import Fraction as F
import hashlib
import json
import math
from pathlib import Path


BLOBS = {
    "__init__": "3bc6afef7bb8b008893543a3880fa40a4efc37e0",
    "api": "ba2356e449ccf1ef1d69e442f56748a541678a69",
    "_contract_types": "081971b8b633039876adb5844fe57b8bc24c3974",
    "_response_numeric": "b38ad67f9c2352e055a4a8eaefbf928747c29afb",
    "axial_observables": "c3fef4d1c6b4c2e60c9d6668d3f6cd0a367e1d04",
    "dynamics": "4283c9929fa8b0df18234a23ea9adf4ebce98510",
    "readouts": "aed43915b9d74e0ae6c0394ebad8960736565e31",
    "z_diagnostics": "535a86588c055f71f6c0637eb50b24c91b3536e5",
    "_runner": "3614f0522dcd92257449d1e9f0f08a13e8dbb659",
    "_records": "1d04c0ad698976c4beedb841af3d5ae085183b6d",
}
FIXTURE = "4811190a7612444783676629bcff5b929eb3b69d933054e29dd00a40a5f18d34"
NAMES = ("onsite_first", "coupling_first", "onsite_squared", "mixed",
         "coupling_squared", "phase_existing_area", "phase_symmetric_pair")


def require(ok, label):
    if not ok:
        raise ValueError(label)


def read_sources(root):
    trees = {}
    for name, digest in BLOBS.items():
        data = (root / (name + ".py")).read_bytes().replace(b"\r\n", b"\n")
        header = f"blob {len(data)}\0".encode()
        require(hashlib.sha1(header + data).hexdigest() == digest, name)
        trees[name] = ast.parse(data)
    return trees


def assigned(tree, name):
    value, = [n.value for n in tree.body if isinstance(n, ast.Assign)
              and any(isinstance(t, ast.Name) and t.id == name for t in n.targets)]
    return value


def fn(tree, name):
    node, = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == name]
    return node


def same(node, expr):
    require(ast.dump(node) == ast.dump(ast.parse(expr, mode="eval").body), expr)


def terms(node):
    """Expand ordered matrix words. Retain all signs, order and multiplicities."""
    if isinstance(node, ast.Name) and node.id in {"eps", "g", "A", "D", "L3"}:
        return [{"eps": "e", "L3": "L"}.get(node.id, node.id)]
    require(isinstance(node, ast.Call) and not node.keywords, ast.dump(node))
    a, b = map(terms, node.args)
    op = node.func.id
    if op == "_add":
        return a + b
    require(op in {"_scale", "_mul", "_mm"}, op)
    left_scalar = all(set(x) <= set("eg") for x in a)
    right_scalar = all(set(x) <= set("eg") for x in b)
    require((left_scalar, right_scalar) == (op != "_mm", op == "_mul"), op)
    return [x + y for x in a for y in b]


def audit_source(trees):
    owner, api = trees["axial_observables"], trees["api"]
    same(assigned(trees["__init__"], "__version__"), "'0.2.0'")
    same(assigned(owner, "AXIAL_OBSERVATION_API_VERSION"), "'1.0.0'")
    same(assigned(trees["dynamics"], "L3"), "((-2,1,1),(1,-2,1),(1,1,-2))")
    exports = ast.literal_eval(assigned(api, "__all__"))
    facade = fn(api, "axial_source_budget")
    for name in ("axial_snapshot", "axial_source_budget"):
        entry = fn(api, name)
        require(name in exports and ast.unparse(entry.body[-1].value.func) == "_axial." + name, name)
        for block in (entry, fn(owner, name)):
            for n in ast.walk(block):
                if isinstance(n, ast.Call):
                    require(ast.unparse(n.func).split(".")[-1] not in
                            {"_step", "step", "step3", "step_ring", "_advance", "phase_sync",
                             "run", "resume", "State"}, name)
                if isinstance(n, (ast.Attribute, ast.Subscript)):
                    require(isinstance(n.ctx, ast.Load), name)
    guard, = [n for n in ast.walk(facade) if isinstance(n, ast.If)
              and any(isinstance(item, ast.Raise) for item in n.body)]
    same(guard.test, "after.update_index != before.update_index + 1")
    compare = fn(owner, "axial_source_budget")
    fields = assigned(compare, "terms").elts + assigned(compare, "phase_terms").elts
    require(all(t.func.id == "_term" for t in fields), "term constructor")
    require(tuple(t.args[0].value for t in fields) == NAMES, "term labels")
    words = [terms(t.args[1]) for t in fields[:5]]
    require(words == [["eDA", "eAD"], ["gLA", "gAL"], ["eeDAD"],
                      ["egDAL", "egLAD"], ["ggLAL"]], words)
    same(assigned(compare, "d"), "_matrix(lambda i,j: _sub(delta[j],delta[i]))")
    same(fields[5].args[1], "_matrix(lambda i,j: _mul(A_tilde[i][j],_sub(cos[i][j],1.0)))")
    same(fields[6].args[1], "_matrix(lambda i,j: _mul(S_tilde[i][j],sin[i][j]))")
    same(assigned(compare, "amplitude_sum"), "_add(A,*(t.A for t in terms))")
    same(assigned(compare, "predicted"), "_area(_add(amplitude_sum,*(t.A for t in phase_terms)))")
    same(assigned(compare, "congruence"), "_area(_mm(_mm(M,A),M))")
    same(assigned(fn(owner, "_sa"), "A"),
         "_matrix(lambda i,j: _sub(_mul(x[i],y[j]),_mul(y[i],x[j])))")


def audit_cases(root):
    raw = (root / "tests/fixtures/axial_v1/reference.json").read_bytes().replace(b"\r\n", b"\n")
    require(hashlib.sha256(raw).hexdigest() == FIXTURE, "reference digest")
    rows = json.loads(raw)["cases"]
    require(len(rows) == 8, "case count")
    for row in rows:
        require(tuple(row["terms"]) == NAMES, row["name"])
        x, y = zip(*([F(float.fromhex(a)), F(float.fromhex(b))] for a, b in row["omega_hex"]))
        for i in range(3):
            for j in range(3):
                a, b = x[i]*y[j], y[i]*x[j]
                exact = a-b
                p, q = float(a), float(b)
                r = math.fsum((p, -q))
                require((r == 0) == (p == q), "cancellation")
                require(not r or F(r)*exact > 0, "sign")
                require(abs(F(r)-exact)*2**53 <= abs(F(p))+abs(F(q))+abs(F(r)), "area bound")
                before = F(row["snapshot"]["A"][i][j])
                after = F(row["predicted"]["A"][i][j])
                delta = sum(F(t["A"][i][j]) for t in row["terms"].values())
                require(abs(before-exact) < F(1, 10**85), "oracle input")
                require(abs(exact + delta - after) < F(1, 10**85), "oracle sum")
    print(f"{len(BLOBS)} pinned modules, two facade routes, seven ordered terms, "
          f"{len(rows)*9} frozen entries checked.")


def audit_reversal():
    """Reproduce the cyclic sum and the centered comparison independently."""
    t = 2.0**-28
    x = (1.0, 1+9*t, 1+5*t)
    y = (1+t, 1+2*t, 1+2*t)
    pairs = ((1, 2), (2, 0), (0, 1))
    exact = [F(x[i])*F(y[j]) - F(y[i])*F(x[j]) for i, j in pairs]
    comp = [math.fsum((x[i]*y[j], -y[i]*x[j])) for i, j in pairs]
    centered = math.fsum(((x[1]-x[0])*(y[2]-y[0]), -(x[2]-x[0])*(y[1]-y[0])))
    require(all(a*F(b) > 0 for a, b in zip(exact, comp)), "three signs")
    require(sum(exact) == 2.0**-54 == centered, "centered sum")
    require(math.fsum(comp) == -(2.0**-52), "reversed sum")
    print("Gamma exactly +2^-54, component sum -2^-52, centered +2^-54.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    root = parser.parse_args().checkout / "kernel_physics"
    audit_source(read_sources(root))
    audit_cases(root)
    audit_reversal()
