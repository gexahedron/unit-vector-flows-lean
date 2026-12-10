"""Reconcile the reviewed reduction with PR233, rebuild, and publish one feature commit."""
from collections import Counter
from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import os
import subprocess
import tempfile

PEER233 = "5248247e1a24878df4f141b0153b37a42d0ecb72"
BASE = PEER233
OLD_BASE = "12c328d9fde7d002071c04dbacc8672493899ad8"
SOURCE = "6ac564811bd5301d84e4b1e0ff70f1837b67c95c"
SOURCE_TREE = "df7581250f3bc23a69fba7481395620ccc165696"
BRANCH = "codex/proof-reduction-20261210-abd9"
HERE = Path("blueprint/evidence/proof-reduction-abd9")
HISTORY = "blueprint/atomic/history/v2-obligation-reduction-abd9-reconciled-before.json"
REPORT = "blueprint/evidence/v2-obligation-reduction-abd9-reconciled-migration.json"
KEY = "v2ObligationReductionAbd9Reconciled"
TARGET = {"nodes": 752, "proved": 616, "open": 126, "conditional": 10, "edges": 1952}
RETIRED = {
    "collar-coverage--disc-class-addition",
    "collar-coverage--disc-collar",
    "continuation-homotopies--parameter-boundary-parity",
    "continuation-homotopies--negative-bubble-remainder",
    "continuation-maps--zero-dimensional-compactness",
    "continuation-maps--finite-counts",
    "continuation-maps--breaking-native-continuity",
    "continuation-maps--breaking-collar",
    "continuation-homotopies--homotopy-count-finiteness",
    "continuation-analysis--parameter-regularity",
}
OVERLAP = {
    "face-pregluing--disc-corrections",
    "collar-coverage--disc-recovery-smoothing",
    "collar-coverage--disc-native-continuity",
    "continuation-homotopies--parameter-compactification",
    "continuation-homotopies--composition-total-energy",
}
PEER_ONLY = {
    "uniform-right-inverse",
    "continuation-homotopies--parameter-fixed-index-energy",
    "continuation-analysis--parameter-chart-cover",
}
PAPER_HASHES = {
    "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex":
        "1fee7eadab9dc87757d58b18a35c3a681dddb0349f09f1db2cc1162362255136",
    "paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf":
        "f582b5395cad8629cfbb66dc658359ee6ea1a3a6e5f30baf230b10a9e18e3f03",
}
SCRIPT = Path(__file__).read_bytes()
RUN = os.environ.get("GITHUB_RUN_ID", "")
RUN_URL = "https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/" + RUN

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def command(*args):
    subprocess.run(list(args), check=True)

def raw(ref, path):
    return subprocess.check_output(["git", "show", ref + ":" + path])

def read(ref, path):
    return json.loads(raw(ref, path))

def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")

def sha(value):
    return hashlib.sha256(value).hexdigest()

def unique(values):
    return list(dict.fromkeys(values))

def counts(nodes, edges=False):
    result = {"nodes": len(nodes), **Counter(n["status"] for n in nodes.values())}
    if edges:
        result["edges"] = sum(len(n["needs"]) for n in nodes.values())
    return result

def closures(nodes):
    cache, visiting = {}, set()
    def visit(key):
        assert key in nodes and key not in visiting, key
        if key not in cache:
            visiting.add(key)
            value = set()
            for dep in nodes[key]["needs"]:
                value.add(dep)
                value.update(visit(dep))
            visiting.remove(key)
            cache[key] = value
        return cache[key]
    for key in nodes:
        visit(key)
    return cache

def remote(branch):
    return git("ls-remote", "origin", "refs/heads/" + branch).split()[0]

# Additive accepted proof/evidence commits cannot alter any reviewed existing contract.
# Snapshot current main, and refuse every modification/deletion/rename or new instruction file.
BASE = remote("main")
assert remote(BRANCH) == SOURCE, "Feature branch moved"
command("git", "fetch", "origin", BASE, SOURCE, OLD_BASE, PEER233)
command("git", "merge-base", "--is-ancestor", PEER233, BASE)
addition_rows = git("diff", "--name-status", PEER233, BASE).splitlines()
additive_main_paths = []
allowed_addition_roots = (
    ".github/workflows/", "JainFirst/", "blueprint/evidence/",
    "ci/lean/", "docs/research/", "docs/validation/", "tools/lean/",
)
for row in addition_rows:
    fields = row.split("\t")
    assert len(fields) == 2 and fields[0] == "A", ("Main changes existing reviewed data", row)
    name = fields[1]
    assert name.startswith(allowed_addition_roots), ("Unreviewed additive path", name)
    assert Path(name).name not in {"AGENTS.md", "SKILL.md"}, ("New instructions require review", name)
    assert not name.startswith(str(HERE) + "/"), ("Concurrent campaign edit", name)
    additive_main_paths.append(name)
assert git("rev-parse", SOURCE + "^{tree}") == SOURCE_TREE
command("git", "checkout", "--detach", BASE)
assert not git("status", "--porcelain")

before_data = read(BASE, "blueprint/milestones.json")
before = {n["id"]: n for n in before_data["nodes"]}
old_data = read(OLD_BASE, "blueprint/milestones.json")
old = {n["id"]: n for n in old_data["nodes"]}
assert set(old) - set(before) == OVERLAP | PEER_ONLY
assert counts(before, True) == {"nodes": 762, "proved": 616, "open": 136, "conditional": 10, "edges": 2040}
assert RETIRED <= set(before) and all(before[k]["status"] == "open" for k in RETIRED)
before_closure = closures(before)

# Copy only this campaign's already published reviews and the reviewed manuscript.
copied = git("ls-tree", "-r", "--name-only", SOURCE, "--", str(HERE)).splitlines()
copied += [
    "blueprint/atomic/history/v2-obligation-reduction-abd9-before.json",
    "blueprint/atomic/history/v2-obligation-reduction-abd9-final-before.json",
    "blueprint/evidence/v2-obligation-reduction-abd9-migration.json",
    "blueprint/evidence/v2-obligation-reduction-abd9-final-migration.json",
    *PAPER_HASHES,
]
for name in copied:
    value = raw(SOURCE, name)
    target = Path(name)
    assert not target.exists() or name in PAPER_HASHES, name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(value)
(HERE / "reconcile_peer233.py").write_bytes(SCRIPT)
for name, expected in PAPER_HASHES.items():
    assert sha(Path(name).read_bytes()) == expected

prior_spec = json.loads((HERE / "final-spec.json").read_text())
prior_patches = json.loads((HERE / "final-patches.json").read_text())
assert set(prior_spec["retireOpen"]) == RETIRED | OVERLAP
reasons = {key: prior_patches["retirementReasons"][key] for key in sorted(RETIRED)}
reasons["continuation-analysis--parameter-regularity"] = (
    "Apply the accepted residual-selection theorem to the original OPEN joint native chart "
    "domains, with state-plus-neck as state and the common relative Hilbert space as parameter. "
    "The current three direct inputs retain all analytic producers. PR233 already derives "
    "a countable subcover from the jointly open parameter/map-preserving homeomorphisms "
    "required by parameter-sections and native-local-zeros, and finite chord/stage coverage. "
    "Choose one c* once in the preassigned ball for every consumer, with the same radius, "
    "identity face, comparison limits and supports. No global chart extension or new "
    "native realization is supplied."
)
replacement = {key: list(before[key]["needs"]) for key in RETIRED}
def expand(key, stack=()):
    assert key in before and key not in stack
    if key not in RETIRED:
        return [key]
    return unique(leaf for dep in replacement[key] for leaf in expand(dep, stack + (key,)))

patches = {}
for key, node in before.items():
    if key in RETIRED:
        continue
    needs = unique(leaf for dep in node["needs"] for leaf in expand(dep))
    if needs != node["needs"]:
        patches[key] = {
            "needs": needs,
            "evidence": node["evidence"] + (
                " The reconciled direct deduction preserves every current same-data prerequisite "
                "and every surviving contract, including PR233's checked-application interfaces. "
                "See evidence/proof-reduction-abd9/reconciled-summary.md."
            ),
        }
    assert not any(c["node"] in RETIRED for c in node.get("conditionalOn", [])), (
        "A new conditional redirect requires a separate exact-hypothesis review", key)
assert len(patches) == 24

selector = "continuation-analysis--parameter-regularity"
historical_inputs = prior_patches["metaPatch"]["derivedWitnessBindings"]["homotopyRelativeParameter"]["reviewedAnalyticInputs"]
analytic_inputs = [
    "continuation-analysis--native-local-zeros" if k == "continuation-analysis--parameter-chart-cover" else k
    for k in historical_inputs
]
cover_inputs = [
    "continuation-analysis--parameter-data",
    "continuation-analysis--parameter-sections",
    "continuation-analysis--native-local-zeros",
    "cylindrical-test-curves--member-chords-finite",
]
assert len(analytic_inputs) == 7
assert set(analytic_inputs + cover_inputs) <= before_closure[selector]
binding = copy.deepcopy(prior_patches["metaPatch"]["derivedWitnessBindings"]["homotopyRelativeParameter"])
binding.update(
    inputs=before[selector]["needs"],
    reviewedAnalyticInputs=analytic_inputs,
    historicalReviewedAnalyticInputsAt12c=historical_inputs,
    review="blueprint/evidence/proof-reduction-abd9/reconciled-mathematical-review.md",
    nativeChartRequirement=(
        "Jointly OPEN native neighborhoods and homeomorphisms preserving (tau,c,u.map) "
        "remain required by the Open parameter-sections realization and the retained "
        "native-local-zeros restriction. Smooth residuals or setwise zero/PDE equivalence "
        "alone are insufficient."
    ),
    derivedCountableCover={
        "retiredProducer": "continuation-analysis--parameter-chart-cover",
        "peerCommit": BASE,
        "inputs": cover_inputs,
        "construction": (
            "Restrict the original joint open chart images to positive neck. Apply second "
            "countability of the original real/Hilbert/continuous-map carrier and weighted "
            "state spaces, countable_cover_nhds, and the existing finite endpoint/stage union. "
            "Retain each selected chart's literal parameters and maps."
        ),
        "review": "blueprint/evidence/native-proof-simplification-round2-20261210/mathematics.md",
        "newHypothesis": False,
    },
)
binding["construction"] += (
    " The countable cover is the already reviewed PR233 deduction from the exact jointly "
    "open native neighborhood homeomorphisms; the original relative realization remains "
    "an explicit Open input."
)

review_text = """# Mathematical reconciliation after PR233

This review concerns immutable current main 5248247e1a24878df4f141b0153b37a42d0ecb72
and the ten additional deductions, after five overlaps with the published fifteen-cut
tree have already landed. Three independent read-only audits reconstructed the
current-needs substitutions and agreed on 752 actions, 616 Formalized, 126 Open,
10 Conditional and 1952 arrows. They found no changed surviving prerequisite closure
except deletion of the ten retired IDs. No Lean compilation is claimed.

## The two changed original targets

Eight of the ten target records are identical to their 12c versions. Disc class
addition and relative parameter regularity have revised assumptions, source lists,
evidence and dependencies. The archive records their CURRENT full records.

Disc class addition retains the same signed class, side, complete chord, marked
representative, attaching node and one common finite-carrier threshold. Coherent
corrections, physical frames and value bounds, centre residual, class stability and
the same smooth maps remain prerequisites. PR233 directly applies already checked
same-region physical-equation and per-stage finite-energy implications before
Strip.mk. Those unchanged Conditional records remain active elsewhere. The two
checked applications change no literal map or class and require no new analytic
adapter. Preserve PR233's direct-application rewiring exactly.

The disc collar target is unchanged and is a punctured collar. The same chosen
scale map is continuous, injective and locally open. Its open-embedding deduction
does not supply full endpoint convergence, converse gluing, coverage or multiplicity.

The relative selector retains three direct prerequisites: parameter-fredholm,
parameter-universal-onto and identity-face-regularity. PR233 derives its countable
chart subcover from the jointly OPEN native neighborhoods and the homeomorphisms
preserving (tau,c,u.map) already required by parameter-sections/native-local-zeros.
The actual relative chart realization remains Open. Smooth residuals or a setwise
zero/PDE equivalence do not discharge it. Second countability, countable_cover_nhds
and finite full-chord/stage coverage select a subcover of those same charts.

Apply residual_isRegularParameterOn_of_fredholm on their original open joint
domains and dense_residual_forall in the one common relative parameter space.
Choose c* ONCE inside the preassigned positive-radius ball before constructing any
consumer. Keep the same radius, identity-at-zero face, comparison limits and
support conditions. Active metadata records the current three direct inputs,
the seven underlying analytic inputs with native-local-zeros replacing the retired
chart-cover action, and the explicit countable-cover deduction. The original
seven-input list is preserved as historical metadata. All these actual inputs
remain prerequisites of all 94 surviving former selector descendants.

## Weighted parity: exact accepted generic results

PR233's homotopy-topology review excludes a weighted-parity shortcut because it
did not identify compiled generic parity and extension heads. The exact unchanged
sources already provide both: NativeCylindricalWeightedBoundary.weight_sum_eq_zero
and NativeCylindricalWeightedBoundary.continuous_of_interior_and_boundary_sequences.

Use the original carrier Y plus B_infinity, where Y contains every unbroken
nonnegative-neck solution and B_infinity is the finite tagged composition and
end-breaking carrier. Y is open because the finite omitted carrier is closed in
the retained Hausdorff topology; it need not be the manifold interior.
parameter-weight-constancy already supplies continuity on Y, including zero neck.
The original class-addition and actual collar-coverage conclusions provide the
eventual boundary weights. Apply the extension theorem on this same carrier, then
the characteristic-two weighted-boundary theorem with the complete geometric
boundary enumeration, INCLUDING zero neck and the original tagged multiplicities.

Thus interior local constancy is not being substituted for geometric boundary
attachment. The actual broken-class, sewing, identity-face count, coverage and
boundary-topology producers remain explicit at weighted-boundary. No new carrier
repartition, homeomorphism or generic extension/parity theorem is required.

## Other surviving reductions

The same-operator nonnegative-index theorem excludes the actual regular remainder
of negative index. The original rigid K fibres inherit full native sequential
compactness from retained extraction, index-zero exclusion and unbroken convergence.
The pinned index-zero isolation theorem applies to the actual state operators and
native zero-chart homeomorphisms. An infinite injective sequence with a convergent
subsequence contradicts isolation, proving finiteness of the entire rigid carrier.

For H counts the actual state-plus-neck operator has index -1+1=0, with c* fixed.
Its original unbroken convergence keeps the limiting neck positive and finite.
PR233's derived fixed-index energy bound uses the same geometric index attachment,
uniform cylindrical energy and original parameter ball. All of those unresolved
producers remain prerequisites; no stronger compactness or new H chart is claimed.

The K recovery continuity proof composes the already required physical readout
and correction continuity in the SAME local source trivializations. Its collar
target is precisely FaceCollars.Space built from those actual maps, so the accepted
open-embedding/reciprocal-neck construction applies. The separate H collar,
full native coverage and convergence-topology requirements are not removed.

## Geometry and source preservation

Only breaking-carrier-finite moves, by dy=691.92 at unchanged x, to the already
visually reviewed row below its two now-direct prerequisites. PR233's checked
energy application makes the former disc-physical-jets movement unnecessary;
preserve that node and every other surviving node, panel and viewport exactly.

PR233's complete-source table, all its source checks and review bases, both peer
audit packets, both before-history archives, all 61 added paths and its seven
modified labyrinth files remain exact. The current node bindings are restricted
only by the ten retirements. The already reviewed 55-page TeX/PDF and all 118 reference
definitions/88 reading windows are reused without manuscript changes. All older
fifteen-cut reports continue to describe the valid historical 6ac/12c snapshot.
"""
(HERE / "reconciled-mathematical-review.md").write_text(review_text)
review_basis = unique(prior_patches["reviewBasis"] + [str(HERE / "reconciled-mathematical-review.md")])
spec = {
    "schema": 1, "date": "2026-12-10", "baseline": BASE,
    "baselineCounts": counts(before),
    "reviewedTargetCounts": {k: v for k, v in TARGET.items() if k != "edges"},
    "retireOpen": sorted(RETIRED), "retireProved": [], "promoteOpen": [],
    "promoteConditional": [], "addedOpen": [],
    "alreadyRetiredByConcurrentMain": sorted(OVERLAP),
    "otherPeerRetirementsPreserved": sorted(PEER_ONLY),
    "layoutAdjustments": {
        "continuation-maps--breaking-carrier-finite":
            prior_spec["layoutAdjustments"]["continuation-maps--breaking-carrier-finite"]
    },
    "preserve": [k for k in prior_spec["preserve"] if k in before and k not in RETIRED],
}
aliases = {key: expand(key) for key in RETIRED}
for key, targets in before_data["meta"].get("aliases", {}).items():
    aliases[key] = unique(leaf for target in targets for leaf in expand(target))
patch = {
    "nodePatches": patches, "retirementReasons": reasons, "replacementNeeds": replacement,
    "reviewBasis": review_basis, "conditionalProducerRedirects": {}, "aliases": aliases,
    "metaPatch": {
        "derivedWitnessBindings": {
            **before_data["meta"].get("derivedWitnessBindings", {}),
            "homotopyRelativeParameter": binding,
        }
    },
}
write(HERE / "reconciled-spec.json", spec)
write(HERE / "reconciled-patches.json", patch)
command("python3", str(HERE / "migrate_blueprint.py"),
        "--repo", ".", "--spec", str(HERE / "reconciled-spec.json"),
        "--patches", str(HERE / "reconciled-patches.json"), "--write",
        "--history", HISTORY, "--report", REPORT, "--audit-key", KEY,
        "--layout-note",
        "The user-authorized reconciled reduction removes ten additional Open deductions "
        "after preserving PR233. Only breaking-carrier-finite moves to its reviewed row; "
        "all other current nodes, panels and viewport remain exact.")

# Reuse the independently reviewed manuscript and its precise reading windows.
references = json.loads(Path("blueprint/math-references.json").read_text())
prior_references = read(SOURCE, "blueprint/math-references.json")
base_references = read(BASE, "blueprint/math-references.json")
assert set(references["nodes"]) == set(before) - RETIRED
for key, value in references["nodes"].items():
    assert value == base_references["nodes"][key] == prior_references["nodes"][key]
assert set(base_references["references"]) == set(prior_references["references"])
for key, value in base_references["references"].items():
    other = prior_references["references"][key]
    assert {k: v for k, v in value.items() if k not in {"page", "endPage"}} == {
        k: v for k, v in other.items() if k not in {"page", "endPage"}}
references["sources"]["manuscript"] = prior_references["sources"]["manuscript"]
references["references"] = prior_references["references"]
write("blueprint/math-references.json", references)

manifest_path = Path("blueprint/atomic/manifest.json")
manifest = json.loads(manifest_path.read_text())
for name in copied:
    if name.startswith("blueprint/atomic/history/"):
        key = name.removeprefix("blueprint/")
        assert key not in manifest["preserved"]
        manifest["preserved"][key] = sha(Path(name).read_bytes())
write(manifest_path, manifest)

summary = """# Ten additional Open obligations removed after concurrent reductions

## Current result

Relative to the unchanged reviewed PR233 proof graph, this integration removes TEN additional
Open actions: 136 to 126. Formalized remains 616; Conditional remains 10. The active
graph has 752 actions and 1952 arrows, with zero new actions or status promotions.
Total unfinished work falls 146 to 136.

The earlier published tree 6ac5648 independently validated fifteen retirements
against 12c (144 to 129 Open). PR233 landed during that publication and overlaps five
of those fifteen. It also removes three other actions. This integration preserves
all eight peer retirements, credits only the remaining ten here, and gives 18 unique
retirements from the shared 144-Open baseline: 144 to 126, with no duplicate credit.

## The ten deductions
"""
summary += "\n".join("- " + key + ": " + reasons[key] for key in sorted(RETIRED))
summary += """

## What stays required

Every surviving current-main statement, assumption, selected witness, status,
conditional hypothesis, source list and reference binding is unchanged. Each
surviving prerequisite closure is exactly its current-main closure with these ten
retired IDs removed. Original records and source contracts are archived before
rewiring. The original full Jain theorem remains Open.

The analytic sections, actual Fredholm and surjectivity constructions, relative
open native charts, correction families, physical equations, endpoint estimates,
class/index bookkeeping, general energy conservation and full coverage remain
explicit. The surviving consumer proofs still need the direct applications and
record-assembly terms; these are proof-route reductions through accepted results,
not ten newly compiled native construction theorems.

The same single c* is chosen once for the entire original relative family in its
preassigned ball. PR233's countable-chart deduction is reused from the jointly OPEN
native neighborhood homeomorphisms; smooth residuals or zero/PDE equivalence alone
are insufficient. Every underlying input remains in each consumer's prerequisite
closure. No radius, parameter, endpoint, weight or representative is reselected.

## Paper, external reuse, validation and preserved progress

The reviewed 55-page manuscript explains the uniform-map estimate, fixed class
tolerance, punctured collars, compactness and composition-energy deductions. Its
abstract names regularity and compactness in the finiteness argument; cochain
space, strip-counting operator, square-zero identity and Floer cohomology appear
in logical order. Endpoint transpose and Hamiltonian sign conventions are stated
explicitly. The unchanged final-manuscript-build-review.json records three
successful compilation passes, no undefined references/citations or overfull
boxes, 88 reading anchors and visual review. PR233 does not change this manuscript.

The external-reuse.md audit compares pinned DeepMind formal-papers, TauCeti,
FormalCommons symplectic-geometry and Damian sources and their actual adapter
costs. No unimported external result receives reduction credit. The useful generic
results already belong to the accepted dependency closure.

Both PR233 audit packets, its61 added paths and seven changed labyrinth files,
all earlier accepted source/evidence, dependency pins and production validators
are preserved. The original migration helper and unchanged blueprint builder are
used. Only the previously reviewed breaking-carrier-finite layout offset remains;
the now-unnecessary disc offset is omitted. The complete source table and current
source checks are preserved.

reconciled-mathematical-review.md explains the exact changed target contracts and
the weighted-parity source comparison. reconciled-validation.json binds the final
metadata/graph/source checks to 5248247. The final-spec/final-validation reports
remain historical records for the successful fifteen-cut publication against 12c.
"""
summary += "\nActual integration base: " + BASE + ". Its " + str(len(additive_main_paths)) + " additive accepted proof/evidence paths since PR233 are preserved byte-exactly; no reviewed existing source, contract, graph or manuscript file changed.\n"
summary += "\nHosted reconciliation and unchanged build: " + RUN_URL + "\n"
(HERE / "reconciled-summary.md").write_text(summary)

updates = [
    ("README.md", "The [reconciled proof simplification]",
     "At the preceding PR233 checkpoint, the [reconciled proof simplification]",
     "blueprint/evidence/proof-reduction-abd9/reconciled-summary.md"),
    ("blueprint/README.md", "The active graph contains **762 actions",
     "The preceding PR233 checkpoint contained **762 actions",
     "evidence/proof-reduction-abd9/reconciled-summary.md"),
    ("leftover_plan.md", "The [current blueprint](blueprint/index.html) has **762 actions",
     "Before this contribution, the [blueprint at PR233](blueprint/index.html) had **762 actions",
     "blueprint/evidence/proof-reduction-abd9/reconciled-summary.md"),
]
for name, old_text, new_text, link in updates:
    value = Path(name).read_text()
    assert old_text in value
    index = value.index(old_text)
    leading = (
        "The [reconciled two-pass reduction](" + link + ") removes **10 additional Open obligations: "
        "136 → 126**, after preserving all eight retirements in PR #233. The active blueprint has "
        "**752 actions and 1952 arrows: 616 Formalized, 126 Open and 10 Conditional**. "
        "No actions are added and no statuses are promoted. Five of the earlier fifteen reviewed "
        "cuts overlap PR #233 and receive no duplicate credit: the combined unique reduction "
        "from the shared 144-Open baseline is 18. All current mathematical contracts, selected "
        "witnesses and genuine analytic producers are retained. The reviewed 55-page manuscript "
        "and its exact reading windows are preserved.\n\n"
    )
    value = value[:index] + leading + value[index:].replace(old_text, new_text, 1)
    if name == "README.md":
        value = value.replace(
            "leave **762 actions and 2040 arrows:", "left **762 actions and 2040 arrows:", 1)
    Path(name).write_text(value)

folder_readme = HERE / "README.md"
folder_readme.write_text(
    "# Current integration after PR233\n\n"
    "See [reconciled-summary.md](reconciled-summary.md): **10 additional Open retirements, "
    "136 → 126**, preserving all peer reductions. The earlier fifteen-cut report is a valid "
    "historical snapshot; five cuts landed independently before this integration.\n\n"
    "## Earlier reviewed snapshots\n\n" + folder_readme.read_text()
)

# Refresh only the migration's output fingerprints for the reviewed reference attachment.
migration = json.loads(Path(REPORT).read_text())
for name in migration["outputSha256"]:
    migration["outputSha256"][name] = sha(Path(name).read_bytes())
migration["manuscriptReferenceUpdate"] = {
    "sourceCommit": SOURCE, "paperSha256": PAPER_HASHES,
    "currentPeerNodeBindingsRetained": True,
    "referenceDefinitions": 118, "reviewedReadingAnchors": 88,
}
write(REPORT, migration)
command("python3", "blueprint/build.py")

after_data = json.loads(Path("blueprint/milestones.json").read_text())
after = {n["id"]: n for n in after_data["nodes"]}
assert set(after) == set(before) - RETIRED
assert counts(after, True) == TARGET
after_closure = closures(after)
allowed_node_changes = {"needs", "evidence", "sources", "mathReferences", "mathContext", "mathReferenceNote"}
for key, node in after.items():
    for field in set(node) | set(before[key]):
        if field not in allowed_node_changes:
            assert node.get(field) == before[key].get(field), (key, field)
    assert after_closure[key] == before_closure[key] - RETIRED, key
assert after_closure[after_data["meta"]["proofRoot"]] | {after_data["meta"]["proofRoot"]} == set(after)
descendants = [k for k in after if selector in before_closure[k]]
assert len(descendants) == 94
for key in descendants:
    assert set(analytic_inputs + cover_inputs) <= after_closure[key]
assert after_data["meta"]["derivedWitnessBindings"]["homotopyRelativeParameter"] == binding

audit_name = "blueprint/" + before_data["meta"]["sourceAudit"]
old_audit, audit = read(BASE, audit_name), json.loads(Path(audit_name).read_text())
assert audit["sourceSha256"] == old_audit["sourceSha256"]
assert len(audit["sourceSha256"]) == 3149
for key, value in old_audit.items():
    if key.startswith("nativeProofSimplificationRound2"):
        assert audit[key] == value
for key, node in after.items():
    a, b = audit["activeContracts"][key], old_audit["activeContracts"][key]
    assert a["sourceChecks"] == b["sourceChecks"]
    assert set(b["reviewBasis"]) <= set(a["reviewBasis"])
    if key not in patches:
        assert a == b
history = json.loads(Path(HISTORY).read_text())
assert {n["id"] for n in history["nodes"]} == RETIRED | set(patches)
assert all(node == before[node["id"]] for node in history["nodes"])
assert all(value == old_audit["activeContracts"][key]
           for key, value in history["sourceAuditContracts"].items())
for name, expected in PAPER_HASHES.items():
    assert sha(Path(name).read_bytes()) == expected

# Independently bind current peer files, untouched source/control trees and copied historical reviews.
peer_changes = git("diff", "--name-only", OLD_BASE, PEER233).splitlines()
peer_preserved = [
    name for name in peer_changes
    if name.startswith("docs/") or name.startswith("blueprint/evidence/native-proof-simplification-round2-")
    or name.startswith("blueprint/atomic/history/native-proof-simplification-round2-")
]
assert len(peer_preserved) == 68, (len(peer_preserved), peer_preserved)
for name in peer_preserved:
    assert Path(name).read_bytes() == raw(BASE, name), name
for name in additive_main_paths:
    assert git("hash-object", name) == git("rev-parse", BASE + ":" + name), name
for name in copied:
    if name != str(HERE / "README.md"):
        assert Path(name).read_bytes() == raw(SOURCE, name), name
for prefix in ["JainFirst", "tools/lean", "ci/lean", ".github", "lean-toolchain", "lake-manifest.json"]:
    assert not git("diff", "--name-only", BASE, "--", prefix), prefix
for name in ["blueprint/build.py", "blueprint/template.html", "blueprint/organized_layout.py"]:
    assert Path(name).read_bytes() == raw(BASE, name)

def walk(tree):
    yield tree
    for child in tree["children"]:
        yield from walk(child)
old_layout = read(BASE, "blueprint/frozen_layout.json")
layout = json.loads(Path("blueprint/frozen_layout.json").read_text())
def node_shapes(tree):
    return {g["attributes"]["id"].removeprefix("node-"): g for g in walk(tree)
            if g["attributes"].get("class") == "node"}
old_shapes, shapes = node_shapes(old_layout), node_shapes(layout)
moved = "continuation-maps--breaking-carrier-finite"
assert set(shapes) == set(after)
assert all(shapes[k] == old_shapes[k] for k in after if k != moved)
assert shapes["collar-coverage--disc-physical-jets"] == old_shapes["collar-coverage--disc-physical-jets"]
for klass in ["proof-area", "proof-panel"]:
    assert [g for g in walk(layout) if g["attributes"].get("class") == klass] == [
        g for g in walk(old_layout) if g["attributes"].get("class") == klass]
assert layout["attributes"] == old_layout["attributes"]
assert migration["layoutAdjustments"] == spec["layoutAdjustments"]

validation = {
    "status": "pass", "baseline": BASE, "previousReviewedFeature": SOURCE,
    "previousReviewedTree": SOURCE_TREE, "run": RUN_URL,
    "beforeCounts": counts(before, True), "afterCounts": TARGET,
    "retiredOpen": sorted(RETIRED), "overlapAlreadyRetiredByPR233": sorted(OVERLAP),
    "otherPeerRetirementsPreserved": sorted(PEER_ONLY),
    "combinedUniqueRetirementsFrom12c": 18, "newActions": 0, "statusPromotions": 0,
    "survivingContractsAndPrerequisiteClosuresPreserved": True,
    "allCurrentSourceFingerprintsPreserved": len(audit["sourceSha256"]),
    "peerFilesPreservedByteExactly": peer_preserved,
    "reviewedPR233Commit": PEER233,
    "additiveMainPathsPreservedByteExactly": additive_main_paths,
    "additiveMainPathCount": len(additive_main_paths),
    "additiveMainGate": "Every difference from the reviewed PR233 snapshot is an addition in a declared proof/evidence/control directory; no existing file or instruction file changes.",
    "currentOriginalRecordsArchived": len(history["nodes"]),
    "singleCommonRelativeParameterRetained": True,
    "formerSelectorDescendantsRetainingAllInputs": len(descendants),
    "layoutOffsets": spec["layoutAdjustments"],
    "otherNodesPanelsAndViewportUnchanged": True,
    "paperSha256": PAPER_HASHES, "referenceDefinitions": 118, "readingAnchors": 88,
    "sourceBuildAndAxiomBoundary": "No Lean source, dependency pin or production validator changed. No new Lean compilation or axiom acceptance claimed.",
    "unchangedBlueprintBuild": True,
    "proofRootStillOpen": after[after_data["meta"]["proofRoot"]]["status"] == "open",
}
assert validation["proofRootStillOpen"]
write(HERE / "reconciled-validation.json", validation)
for name in migration["outputSha256"]:
    migration["outputSha256"][name] = sha(Path(name).read_bytes())
write(REPORT, migration)

command("git", "add", "README.md", "leftover_plan.md", "blueprint",
        "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex",
        "paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf")
changed = git("diff", "--cached", "--name-only", BASE).splitlines()
assert all(name in {"README.md", "leftover_plan.md"} or
           name.startswith(("blueprint/", "paper/v2_simplified_main/")) for name in changed)
command("git", "diff", "--cached", "--check")
assert not git("diff", "--name-only")
assert remote("main") == BASE, "Main changed during reconciliation; hold publication for review"
assert remote(BRANCH) == SOURCE, "Feature changed during reconciliation"
tree = git("write-tree")
command("git", "config", "user.name", "github-actions[bot]")
command("git", "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
commit = git("commit-tree", tree, "-p", BASE, "-p", SOURCE,
             "-m", "proof: reconcile ten further Open retirements with parallel simplifications")
command("git", "push", "origin", commit + ":refs/heads/" + BRANCH)
assert remote(BRANCH) == commit
receipt = {**validation, "commit": commit, "tree": tree,
           "featureBranch": BRANCH, "changedPaths": changed}
print(json.dumps(receipt, indent=2), flush=True)
summary_file = os.environ.get("GITHUB_STEP_SUMMARY")
if summary_file:
    with open(summary_file, "a") as stream:
        stream.write("# Reconciled ten-obligation reduction\n\n")
        stream.write("Published commit " + commit + ", tree " + tree + ".\n\n")
        stream.write("Open 136 to 126; Formalized 616 and Conditional 10 unchanged. "
                     "Five overlaps receive no duplicate credit.\n\n")
        stream.write(RUN_URL + "\n")
