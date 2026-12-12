"""Check this revision against the declared Git parent. Run with Python and pypdf."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from io import BytesIO
from itertools import product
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
    labels = rb"\\label\{([^}]+)\}"
    previous_labels, new_labels = [set(re.findall(labels, t)) for t in (old, new)]
    assert previous_labels - new_labels == {
        b"eq:triangle-potential", b"lem:round-disc-regularity",
        b"par:disc-gluing-hypotheses", b"par:disc-quantitative-coverage",
    }
    assert {b"eq:pair-square", b"eq:split-square", b"eq:small-trip", b"eq:closed-norm",
            b"eq:splice-distance", b"eq:jet-lipschitz", b"lem:quadratic", b"lem:order"} <= new_labels
    items = rb"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}"
    assert re.findall(items, old) == re.findall(items, new)
    assert old.split(b"\\begin{document}")[0] == new.split(b"\\begin{document}")[0]

    def urls(reader):
        result = set()
        for page in reader.pages:
            for ref in page.get("/Annots", []):
                link = ref.get_object()
                if link.get("/Subtype") != "/Link" or "/A" not in link:
                    continue
                action = link["/A"]
                if "/URI" not in action:
                    continue
                x, y, r, t = link["/Rect"]
                assert 0 <= x < r <= page.mediabox.width and 0 <= y < t <= page.mediabox.height
                result.add(str(action["/URI"]))
        return result

    reader = PdfReader(pdf)
    links = urls(reader)
    assert links and links == urls(PdfReader(BytesIO(original(pdf))))
    pages, body = [], []
    for i, page in enumerate(reader.pages, 1):
        content = page.extract_text()
        pages.append(normalize(content))
        lines = content.splitlines()
        while lines and normalize(lines[0]) in {str(i), "aislop", "graphpuzzlesii2" + str(i)}:
            lines.pop(0)
        body.append(normalize("\n".join(lines)))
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
        assert entry["texLabel"].encode() in new_labels, key
        assert any(normalize(entry["search"]) in "".join(p[a-1:b]) for p in (pages, body)), key
        found.add(key)
    assert found == LEDGER["paperSearches"].keys()
    return len(found), len(links)


def check_strip_proofs(nodes):
    receipt = read("evidence/native-limit-uniqueness-ba51/acceptance.json")
    commit = receipt["proofCommit"]
    assert commit == "48d2cf79ff4e0394e1ade73797eb36e80d83b733"
    assert receipt["status"] == "accepted-exact-proof-and-original-mathematical-contract"
    run = receipt["primary"]
    assert (run["run"], run["attempt"], run["conclusion"]) == (48268937741, 1, "success")
    inventory = receipt["compiledSourceInventory"]
    raw = (ROOT / inventory["path"]).read_bytes()
    assert sha256(raw).hexdigest() == inventory["sha256"]
    hashes = json.loads(raw)
    folder = "JainFirst/Unconditional/NativeLimitUniqueness"
    files = {f"{folder}/{name}.lean" for name in ("StripNative", "Reading", "Main", "Audit")}
    for path in files:
        actual = (ROOT / path).read_bytes()
        assert actual == subprocess.check_output(["git", "show", f"{commit}:{path}"], cwd=ROOT)
        assert hashes[path] == sha256(actual).hexdigest()
    proof = (ROOT / folder / "StripNative.lean").read_text()
    audit = (ROOT / folder / "Audit.lean").read_text().splitlines()[205:208]
    assert len(LEDGER["existingStripSubcases"]) == 3
    for k, theorem in LEDGER["existingStripSubcases"].items():
        assert nodes[k]["status"] == "proved" and files <= set(nodes[k]["files"])
        assert f"theorem {theorem}\n" in proof
        assert any(f'JainFirst.Unconditional.NativeLimitUniqueness.{theorem}, "theorem"' in s for s in audit)


def check_positions(shared):
    def screen(view, key):
        node = view[3][key]
        offset = float(view[0]["height"].removesuffix("pt"))
        assert view[1]["transform"] == f"translate(0 {offset})"
        if "points" in node:
            points = [tuple(map(float, s.split(","))) for s in node["points"].split()]
            return tuple((x, round(offset + y, 2)) for x, y in points)
        return float(node["cx"]), round(offset + float(node["cy"]), 2)

    for name in ("frozen_layout.json", "dependency_tree_layout.json"):
        prior, now = positions(read(name, previous=True)), positions(read(name))
        assert prior[3].keys() & now[3].keys() == shared
        moved = {k for k in shared if screen(prior, k) != screen(now, k)}
        if name == "frozen_layout.json":
            assert prior[:2] == now[:2] and len(now[2]) == len(prior[2]) == 41
            assert moved == {"vertex-zero"}
            assert all(prior[3][k] == now[3][k] for k in shared - moved)
        else:
            assert moved == {"vertex-zero", "target", "compact-comparisons--identity-face-count",
                             "compact-comparisons--parameter-fixed-index-energy"}
    for name in ("layout-audit.json", "tree-layout-audit.json"):
        audit = read(name)
        assert not audit["issues"]
        assert set(audit["direction_checks"].values()) == {LEDGER["afterEdges"]}


def check_graph():
    current = read("milestones.json")
    nodes = keyed(current["nodes"])
    previous = keyed(read("milestones.json", previous=True)["nodes"])
    retired = previous.keys() - nodes.keys()
    assert retired == LEDGER["retired"].keys()
    assert sum(previous[k]["status"] == "open" for k in retired) == 20
    assert {"collar-coverage--disc-slice-normalization", "face-pregluing--disc-physical-normalization",
            "collar-coverage--disc-coverage", "collar-coverage--disc-quantitative-entry",
            "face-pregluing--disc-newton-bound", "pair-square--local-height-curvature",
            "ordinary-low-dimensional-compactification--limit-uniqueness"} <= retired
    introduced = set(LEDGER["introducedOpen"])
    assert len(introduced) == 17 and all(nodes[k]["status"] == "open" for k in introduced)
    assert nodes.keys() - previous.keys() == introduced | LEDGER["existingStripSubcases"].keys()
    check_strip_proofs(nodes)
    shared = nodes.keys() & previous.keys()
    changed = {k for k in shared if previous[k] != nodes[k]}
    assert changed == set(LEDGER["updated"])
    assert all(previous[k]["status"] == nodes[k]["status"] for k in shared)
    assert all(nodes[k]["status"] != "proved" for k in changed)
    for k in shared:
        if nodes[k]["status"] == "open":
            # Keep the original assertion, hypotheses and witness bindings verbatim.
            diff = {f for f in nodes[k].keys() | previous[k].keys() if nodes[k].get(f) != previous[k].get(f)}
            assert diff <= {"needs", "files", "evidence"}, (k, diff)
    assert not LEDGER["newLeanAcceptance"] and not LEDGER["statusPromotions"]
    assert Counter(n["status"] for n in previous.values()) == LEDGER["beforeCounts"]
    assert Counter(n["status"] for n in nodes.values()) == LEDGER["afterCounts"]

    def edges(graph):
        return {(source, k) for k, n in graph.items() for source in n["needs"]}

    old, new = edges(previous), edges(nodes)
    assert len(old) == LEDGER["beforeEdges"] and len(new) == LEDGER["afterEdges"]
    assert old - new == set(map(tuple, LEDGER["removedEdges"]))
    assert new - old == set(map(tuple, LEDGER["addedEdges"]))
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
    before = read("math-references.json", previous=True)
    after = read("math-references.json")
    reference_only = {k for k in shared - changed if before["nodes"][k] != after["nodes"][k]}
    assert reference_only == set(LEDGER["referenceOnly"])
    assert saved["additionalReferenceHistory"] == {k: before["nodes"][k] for k in reference_only}
    assert saved["previousManuscriptSource"] == before["sources"]["manuscript"]
    assert saved["previousManuscriptReferences"] == {
        k: v for k, v in before["references"].items() if v["source"] == "manuscript"}
    assert all("disc collars" not in v["context"] for v in after["nodes"].values())
    check_positions(shared)

    @lru_cache(None)
    def ancestors(k):
        inputs = set(nodes[k]["needs"])
        return inputs.union(*(ancestors(dep) for dep in inputs))

    target = current["meta"]["proofRoot"]
    assert ancestors(target) | {target} == nodes.keys()
    bindings = current["meta"]["derivedWitnessBindings"]
    assert "discCofinalCollars" not in bindings
    for binding in bindings.values():
        for field in ("inputs", "consumers", "reviewedAnalyticInputs"):
            assert set(binding.get(field, [])) <= nodes.keys()
    comparison = bindings["splitOrderComparison"]
    assert set(comparison["inputs"]) == {
        "vertex-zero--torus-chord-bound", "vertex-zero--nearby-height",
        "vertex-zero--common-torus-end", "vertex-zero--small-round-trip"}
    for k in comparison["consumers"]:
        if k != "vertex-zero--nilpotent":
            assert set(comparison["inputs"]) <= ancestors(k)
    assert {"vertex-zero--small-round-trip", "vertex-zero--crossing-energy",
            "compact-comparisons--matched-index"} <= ancestors("vertex-zero--nilpotent")
    assert {"class-stabilization--critical-source-class", "generic-topology--cut-weighted-ends",
            "ordinary-low-dimensional-compactification--trine-index-two-breaking",
            "trine-potential--basis-degrees", "round-disc-counts--native-height-torus-transport",
            *LEDGER["existingStripSubcases"]} <= ancestors("pair-square--degree-support")
    assert {"vertex-zero--split-square", "vertex-zero--common-torus-end",
            "vertex-zero--nearby-height", "vertex-zero--torus-chord-bound",
            "vertex-zero--nilpotent", "vertex-zero--crossing-energy", "vertex-zero--small-round-trip",
            "compact-comparisons--matched-index", "compact-comparisons--based-homotopy-identities",
            "compact-comparisons--chain-map-identities"} <= ancestors("vertex-zero--incidence-order")
    assert {"pair-square--degree-support", "vertex-zero--incidence-order",
            "vertex-zero--invariant-quadratic"} <= ancestors("vertex-zero--dual-numbers")
    assert {e["node"] for e in nodes["vertex-zero"]["conditionalOn"]} == {
        "vertex-zero--dual-numbers", "vertex-zero--reversed-product"}
    for k in ("continuation-homotopies", "compact-comparisons--chain-map-identities",
              "compact-comparisons--based-homotopy-identities", "cylindrical-comparison--comparison-chain-maps"):
        assert {"continuation--splice-distance", "continuation--profile-uniqueness",
                "generic-topology--cut-weighted-ends", "continuation-maps--energy-tightness"} <= ancestors(k)
    for result, kind, family in [
        ("continuation-homotopies", "moving", "continuation-homotopies"),
        ("compact-comparisons--based-homotopy-identities", "compact", "compact-homotopies"),
    ]:
        for face in ("composition", "end-breaking"):
            branch = family + "--" + face
            assert branch + "-coverage" in ancestors(result)
            assert {kind + "-homotopy--fibre-coefficient", branch + "-uniform-frames",
                    branch + "-uniform-inverse"} <= ancestors(branch + "-coverage")
    assert sha256((ROOT / LEDGER["report"]).read_bytes()).hexdigest() == LEDGER["reviewSha256"]
    return len(shared)


def check_quadratics():
    # Evaluate all six-term sums on the three nonzero binary points.
    # These three evaluations determine a homogeneous binary quadratic.
    for a1, a2, a3, b1, b2, b3 in product(range(2), repeat=6):
        a, b, c = a2 ^ b1 ^ b3, a1 ^ a2 ^ a3, a1 ^ b2 ^ b3
        for x, y in ((1, 0), (0, 1), (1, 1)):
            z = x ^ y
            cleared = a1*y*z + a2*x*z + a3*x*y + b1*x*x + b2*y*y + b3*z*z
            assert cleared % 2 == (a*x*x + b*x*y + c*y*y) % 2

    # Coefficients in the order x^2, xy, y^2, on the plane z=x+y.
    fixed = set()
    for a, b, c in product(range(2), repeat=3):
        if (a, b, c) == (c, b, a) == (a ^ b ^ c, b, c):
            fixed.add((a, b, c))
    assert fixed == {(0, 0, 0), (1, 1, 1)}

    # F4 = F2[w]/(w^2+w+1), in the basis 1,w. A dual number is a pair.
    def mul(a, b):
        value = (a * (b & 1)) ^ (a << 1 if b & 2 else 0)
        return value ^ (7 if value & 4 else 0)

    def times(s, t):
        a, b = s
        c, d = t
        return mul(a, c), mul(a, d) ^ mul(b, c)

    x, y, z = (1, 0), (2, 1), (3, 1)
    xyz = times(x, times(y, z))
    assert xyz[0] and times(y, y) == (3, 0)
    candidate = tuple(a ^ b ^ c for a, b, c in zip(x, y, times(y, y)))
    assert candidate == (0, 1)
    for a, b in product(range(4), repeat=2):
        norm = times((a, b), (mul(a, a), mul(b, b)))
        for unit in product(range(1, 4), range(4)):
            assert times(xyz, times(unit, norm)) != candidate


if __name__ == "__main__":
    check_quadratics()
    print("Checked 64 possible supports, eight binary quadratics and 192 dual-number norm tests.")
    print(f"Checked {check_graph()} shared actions, both views, three strip proofs and all archived contracts.")
    searches, links = check_paper()
    print(f"Checked {searches} manuscript searches and {links} distinct external PDF destinations.")
