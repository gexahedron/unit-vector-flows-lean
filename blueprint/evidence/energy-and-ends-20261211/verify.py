"""Check this revision against the declared Git parent. Run with Python and pypdf."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import unicodedata

from pypdf import PdfReader


HERE = Path(__file__).resolve().parent
BLUEPRINT = HERE.parents[1]
ROOT = BLUEPRINT.parent
LEDGER = json.loads((HERE / "migration.json").read_text())
BASE = LEDGER["baseline"]


def original(path):
    name = path.relative_to(ROOT).as_posix()
    return subprocess.check_output(["git", "show", f"{BASE}:{name}"], cwd=ROOT)


def read(name, *, previous=False):
    path = BLUEPRINT / name
    return json.loads(original(path) if previous else path.read_bytes())


def keyed(nodes):
    result = {n["id"]: n for n in nodes}
    assert len(result) == len(nodes)
    return result


def normalize(value):
    return "".join(c for c in unicodedata.normalize("NFKD", value).casefold() if c.isalnum())


def positions(layout):
    # Skip titles, hyperlinks and text. Compare every surviving ellipse and polygon.
    graph = next(e for e in layout["children"] if e["tag"].endswith("}g"))
    frames, nodes = [], {}

    def shape(group):
        if group["tag"].endswith(("}ellipse", "}polygon")):
            return group["attributes"]
        return next((s for c in group["children"] if (s := shape(c)) is not None), None)

    for g in graph["children"]:
        a = g["attributes"]
        if a.get("class") in {"proof-area", "proof-panel"}:
            frames.append(g)
        elif a.get("class") == "node":
            node = a["id"].removeprefix("node-")
            nodes[node] = shape(g)
            assert nodes[node]
    return layout["attributes"], graph["attributes"], frames, nodes


def check_paper():
    refs = read("math-references.json")
    book = refs["sources"]["manuscript"]
    pdf = ROOT / book["path"]
    tex = ROOT / book["tex"]
    assert book == LEDGER["manuscript"]
    assert sha256(pdf.read_bytes()).hexdigest() == book["sha256"]
    assert sha256(tex.read_bytes()).hexdigest() == book["texSha256"]
    old, new = original(tex), tex.read_bytes()
    for pattern in [rb"\\label\{([^}]+)\}", rb"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}"]:
        assert set(re.findall(pattern, old)) <= set(re.findall(pattern, new))
    assert old.split(b"\\begin{document}")[0] == new.split(b"\\begin{document}")[0]
    pages = [normalize(p.extract_text()) for p in PdfReader(pdf).pages]
    assert len(pages) == book["pages"]
    prior = read("math-references.json", previous=True)
    for k, item in prior["references"].items():
        if item["source"] != "manuscript":
            assert item == refs["references"][k]
    found = set()
    for key, entry in refs["references"].items():
        if entry["source"] != "manuscript":
            continue
        a, b, _ = LEDGER["paperSearches"][key]
        assert entry["page"] <= a <= b <= entry["endPage"]
        assert normalize(entry["search"]) in "".join(pages[a-1:b]), key
        found.add(key)
    assert found == LEDGER["paperSearches"].keys()
    return len(found)


def check_graph():
    current = read("milestones.json")
    nodes = keyed(current["nodes"])
    previous = keyed(read("milestones.json", previous=True)["nodes"])
    assert previous.keys() - nodes.keys() == LEDGER["retired"].keys()
    assert nodes.keys() - previous.keys() == set(LEDGER["introducedOpen"])
    shared = nodes.keys() & previous.keys()
    changed = {k for k in shared if previous[k] != nodes[k]}
    assert changed == set(LEDGER["updated"])
    assert all(previous[k]["status"] == nodes[k]["status"] for k in shared)
    assert all(nodes[k]["status"] == "open" for k in LEDGER["introducedOpen"])
    assert all(previous[k] == n for k, n in nodes.items() if n["status"] == "proved")
    assert Counter(n["status"] for n in nodes.values()) == LEDGER["afterCounts"]
    assert sum(len(n["needs"]) for n in nodes.values()) == LEDGER["afterEdges"]
    saved = json.loads((ROOT / LEDGER["history"]).read_text())
    affected = changed | LEDGER["retired"].keys()
    assert keyed(saved["nodes"]) == {k: previous[k] for k in affected}
    for path, key, field in [
        ("atomic/decisions.json", "nodes", "decisions"),
        ("math-references.json", "nodes", "mathReferences"),
        ("evidence/complete-source-audit.json", "activeContracts", "sourceAuditContracts"),
    ]:
        orig = read(path, previous=True)[key]
        assert saved[field] == {k: orig[k] for k in affected}
    for suffix in ["frozen_layout.json", "dependency_tree_layout.json"]:
        prior = positions(read(suffix, previous=True))
        now = positions(read(suffix))
        assert prior[:3] == now[:3]
        assert all(prior[3][k] == now[3][k] for k in shared)
    for name in ["layout-audit.json", "tree-layout-audit.json"]:
        audit = read(name)
        assert not audit["issues"]
        assert set(audit["direction_checks"].values()) == {LEDGER["afterEdges"]}

    @lru_cache(None)
    def ancestors(k):
        inputs = set(nodes[k]["needs"])
        return inputs.union(*(ancestors(dep) for dep in inputs))

    target = current["meta"]["proofRoot"]
    assert ancestors(target) | {target} == nodes.keys()
    methods = {
        "continuation-maps--separate-breakings": ("continuation-maps--fixed-transition-integral",
                                                 "continuation-maps--chain-index-identity"),
        "continuation-homotopies--separate-ends": ("continuation-homotopies--moving-transition-integral",
                                                  "continuation-homotopies--parameter-chain-index-identity"),
        "compact-homotopies--separate-ends": ("compact-comparisons--compact-transition-integral",
                                             "compact-comparisons--parameter-chain-index-identity"),
    }
    for conclusion, prerequisites in methods.items():
        required = {"continuation-maps--energy-tightness", *prerequisites}
        assert required <= ancestors(conclusion)
    for k in ("pair-square--local-height-curvature", "continuation-homotopies",
              "compact-comparisons--chain-map-identities", "compact-comparisons--based-homotopy-identities",
              "cylindrical-comparison--comparison-chain-maps"):
        assert "generic-topology--cut-weighted-ends" in ancestors(k)
    assert {"face-pregluing--disc-physical-normalization", "face-pregluing--disc-newton-bound",
            "collar-coverage--disc-slice-normalization", "collar-coverage--disc-quantitative-entry",
            "collar-coverage--disc-coverage"} <= ancestors("pair-square--local-height-curvature")
    assert {e["node"] for e in nodes["vertex-zero"]["conditionalOn"]} == {
        "pair-square--local-height-curvature", "vertex-zero--reversal-transport"}
    assert sha256((ROOT / LEDGER["report"]).read_bytes()).hexdigest() == LEDGER["reviewSha256"]
    return len(shared)


if __name__ == "__main__":
    print(f"Checked {check_graph()} surviving positions per view and all archived contracts.")
    print(f"Checked {check_paper()} manuscript searches and preserved all previous labels.")
