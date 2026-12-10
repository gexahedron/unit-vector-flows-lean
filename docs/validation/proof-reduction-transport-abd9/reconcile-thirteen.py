"""Preserve compatible current main, apply thirteen reviewed deductions, and publish."""
from collections import Counter
from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import tempfile

PEER233 = "5248247e1a24878df4f141b0153b37a42d0ecb72"
REVIEWED = "9be8d8d1fdd271c2bebccd57bb9890de8c01b5ec"
BASE = REVIEWED
OLD_BASE = "12c328d9fde7d002071c04dbacc8672493899ad8"
SOURCE = "6ac564811bd5301d84e4b1e0ff70f1837b67c95c"
SOURCE_TREE = "df7581250f3bc23a69fba7481395620ccc165696"
BRANCH = "codex/proof-reduction-20261210-abd9"
HERE = Path("blueprint/evidence/proof-reduction-abd9")
HISTORY = "blueprint/atomic/history/v2-obligation-reduction-abd9-reconciled-before.json"
REPORT = "blueprint/evidence/v2-obligation-reduction-abd9-reconciled-migration.json"
KEY = "v2ObligationReductionAbd9Reconciled"
REVIEWED_BEFORE = {"nodes": 751, "proved": 610, "open": 131, "conditional": 10, "edges": 2008}
REVIEWED_AFTER = {"nodes": 738, "proved": 610, "open": 118, "conditional": 10, "edges": 1898}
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
    "continuation-maps",
    "transverse-test-image--continuation-boundary-count",
    "capped-weights--continuation-broken-class",
}
NEW_THREE = {
    "continuation-maps", "transverse-test-image--continuation-boundary-count",
    "capped-weights--continuation-broken-class",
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
ROUTE_SCRIPT = Path(__file__).with_name("carrier-routes.py").read_bytes()
RUN = os.environ.get("GITHUB_RUN_ID", "")
RUN_URL = "https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/" + RUN
sys.dont_write_bytecode = True
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"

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

# Reconcile only against a descendant whose changes are disjoint from the reviewed
# mathematical interfaces. Preserve its entire tree before applying the deductions.
BASE = remote("main")
assert remote(BRANCH) == SOURCE, "Feature branch moved"
command("git", "fetch", "origin", BASE, SOURCE, OLD_BASE, PEER233, REVIEWED)
command("git", "merge-base", "--is-ancestor", REVIEWED, BASE)
compatible_main_changes = git("diff", "--name-status", REVIEWED, BASE).splitlines()
for row in compatible_main_changes:
    for name in row.split("\t")[1:]:
        assert Path(name).name not in {"AGENTS.md", "SKILL.md"}, ("Changed instructions require review", name)
        assert not name.startswith(str(HERE) + "/"), ("Concurrent campaign edit", name)
for name in ["blueprint/build.py", "blueprint/template.html", "blueprint/organized_layout.py",
             "lean-toolchain", "lake-manifest.json", "lakefile.toml", *PAPER_HASHES]:
    assert raw(BASE, name) == raw(REVIEWED, name), ("Reviewed control/pin/paper changed", name)
assert git("rev-parse", SOURCE + "^{tree}") == SOURCE_TREE
command("git", "checkout", "--detach", BASE)
assert not git("status", "--porcelain")

before_data = read(BASE, "blueprint/milestones.json")
before = {n["id"]: n for n in before_data["nodes"]}
old_data = read(OLD_BASE, "blueprint/milestones.json")
old = {n["id"]: n for n in old_data["nodes"]}
reviewed_data = read(REVIEWED, "blueprint/milestones.json")
reviewed = {n["id"]: n for n in reviewed_data["nodes"]}
assert counts(reviewed, True) == REVIEWED_BEFORE
assert OVERLAP | PEER_ONLY <= set(old) - set(before)
assert RETIRED <= set(before) and all(before[k]["status"] == "open" for k in RETIRED)
before_closure = closures(before)
reviewed_closure = closures(reviewed)
contract_fields = ("id", "title", "group", "statement", "assumptions", "witnesses", "conditionalOn", "evidence", "files", "needs")
footprint = set(RETIRED)
for key in RETIRED:
    assert before[key] == reviewed[key], ("Reviewed target changed", key)
    assert before_closure[key] == reviewed_closure[key], ("Target prerequisites changed", key)
    footprint.update(reviewed_closure[key])
reviewed_consumers = {k for k, n in reviewed.items() if set(n["needs"]) & RETIRED} - RETIRED
actual_consumers = {k for k, n in before.items() if set(n["needs"]) & RETIRED} - RETIRED
assert actual_consumers == reviewed_consumers, "Changed direct consumers require review"
footprint.update(reviewed_consumers)
footprint.update(k for k in reviewed if reviewed_closure[k] & RETIRED)
footprint.add(reviewed_data["meta"]["proofRoot"])
for key in footprint:
    assert key in before
    for field in contract_fields:
        assert before[key].get(field) == reviewed[key].get(field), ("Reviewed interface changed", key, field)
for key in reviewed_consumers:
    assert before[key]["needs"] == reviewed[key]["needs"], ("Consumer requirements changed", key)
def exact_reference_users(nodes):
    result = {}
    for key, node in nodes.items():
        witness_refs = {k: v for k, v in node.get("witnesses", {}).items() if v in RETIRED}
        conditions = [c for c in node.get("conditionalOn", []) if c["node"] in RETIRED]
        if witness_refs or conditions:
            result[key] = {"witnesses": witness_refs, "conditions": conditions}
    return result
assert exact_reference_users(before) == exact_reference_users(reviewed), "Retired-ID references changed"
def affected_aliases(meta):
    return {k: v for k, v in meta.get("aliases", {}).items() if k in RETIRED or set(v) & RETIRED}
assert affected_aliases(before_data["meta"]) == affected_aliases(reviewed_data["meta"]), "Retired-ID aliases changed"
def contains_retired_reference(value):
    if isinstance(value, str):
        return value in RETIRED
    if isinstance(value, list):
        return any(contains_retired_reference(v) for v in value)
    if isinstance(value, dict):
        return any(contains_retired_reference(k) or contains_retired_reference(v) for k, v in value.items())
    return False
for section in ("derivedWitnessBindings", "derivedConditionalPremises"):
    def referencing_bindings(meta):
        return {k: v for k, v in meta.get(section, {}).items() if contains_retired_reference(k) or contains_retired_reference(v)}
    assert referencing_bindings(before_data["meta"]) == referencing_bindings(reviewed_data["meta"]), section
for key, value in reviewed_data["meta"].get("derivedWitnessBindings", {}).items():
    assert before_data["meta"].get("derivedWitnessBindings", {}).get(key) == value
for field in ("proofRoot", "target", "actionContractVersion", "statusPolicy", "sourceAudit"):
    assert before_data["meta"].get(field) == reviewed_data["meta"].get(field), field
audit_name = "blueprint/" + before_data["meta"]["sourceAudit"]
reviewed_audit, before_audit = read(REVIEWED, audit_name), read(BASE, audit_name)
assert len(reviewed_audit["sourceSha256"]) == 3165
tracked_modes = {entry.split("\t", 1)[1]: entry.split(" ", 1)[0]
                 for entry in git("ls-files", "-s", "-z").split("\0") if entry}
reviewed_modes = {entry.split("\t", 1)[1]: entry.split(" ", 1)[0]
                  for entry in git("ls-tree", "-r", "-z", REVIEWED).split("\0") if entry}
for name, fingerprint in reviewed_audit["sourceSha256"].items():
    assert before_audit["sourceSha256"].get(name) == fingerprint, ("Reviewed source changed", name)
    assert tracked_modes.get(name) in {"100644", "100755"}, ("Reviewed source is not a regular tracked file", name)
    assert tracked_modes[name] == reviewed_modes.get(name), ("Reviewed source mode changed", name)
    assert not Path(name).is_symlink() and sha(Path(name).read_bytes()) == fingerprint, name
reviewed_refs, before_refs = read(REVIEWED, "blueprint/math-references.json"), read(BASE, "blueprint/math-references.json")
assert reviewed_refs["references"] == before_refs["references"], "Manuscript reference definitions changed"
assert reviewed_refs["sources"] == before_refs["sources"], "Reviewed reference sources changed"
for key in footprint:
    assert reviewed_refs["nodes"][key] == before_refs["nodes"][key], ("Reviewed reference binding changed", key)
assert not ({"homotopyRelativeParameter", "canonicalContinuationOperator"} &
            set(before_data["meta"].get("derivedWitnessBindings", {})))
assert "continuationLocalFullnessContinuity" not in before_data["meta"].get("derivedConditionalPremises", {})
later_peer_retirements = sorted(set(old) - set(before) - OVERLAP - PEER_ONLY)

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
(HERE / "reconcile_thirteen.py").write_bytes(SCRIPT)
(HERE / "carrier-routes.py").write_bytes(ROUTE_SCRIPT)
for name, expected in PAPER_HASHES.items():
    assert sha(Path(name).read_bytes()) == expected

prior_spec = json.loads((HERE / "final-spec.json").read_text())
prior_patches = json.loads((HERE / "final-patches.json").read_text())
assert set(prior_spec["retireOpen"]) == (RETIRED - NEW_THREE) | OVERLAP
reasons = {key: prior_patches["retirementReasons"][key] for key in sorted(RETIRED - NEW_THREE)}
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
reasons["continuation-maps"] = (
    "For each original selected K, use its full native input and output chord carriers "
    "and the entire index-zero native fibre. Sum its original weights to form the "
    "rectangular matrix with output rows and input columns, and define Phi_K by "
    "the pinned Matrix.mulVecLin. Define this map once and share it across all nine "
    "consumers. Native input is at the positive end and output at the negative end. "
    "Fintype.ofFinite supplies only enumeration of the already finite complete carriers; "
    "no subset, reindexing, new parameter or chain-map identity is assumed."
)
reasons["transverse-test-image--continuation-boundary-count"] = (
    "On the exact native compactification I plus B supplied by FaceCollars.exists_compactification, "
    "use its first-countable Hausdorff topology, open native inclusion, literal finite "
    "boundary and original convergence criterion. Native class local constancy gives "
    "interior weight continuity. The retained same-map class addition beyond the common "
    "threshold, full tail coverage, sewing and original autonomous/moving weight "
    "identifications give eventual boundary product weights. Apply the already accepted "
    "NativeCylindricalWeightedBoundary.continuous_of_interior_and_boundary_sequences "
    "and weight_sum_eq_zero in the same characteristic-two field."
)
reasons["capped-weights--continuation-broken-class"] = (
    "The retained fixed-K coherent class-addition and H parameter-class-addition "
    "actions already give the class equalities on the original actual recoveries. "
    "Restrict the SAME collars to their existing sufficiently late rays or sufficiently "
    "small identity-face intervals; finite face carriers allow a common threshold. "
    "These boundary germs supply the sole weighted-boundary consumer. Preserve the "
    "original data, tau, common c*, full matched paths, labels and recovery maps. "
    "No equality on an arbitrary unshrunk collar, new homotopy or changed class is assumed."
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
    for condition in node.get("conditionalOn", []):
        assert condition["node"] not in RETIRED or (
            key == "continuation-maps--breaking-local-fullness" and
            condition["node"] == "continuation-maps--breaking-native-continuity"
        ), ("A new conditional redirect requires exact-hypothesis review", key)
assert len(patches) == 32

local_fullness = "continuation-maps--breaking-local-fullness"
native_continuity = "continuation-maps--breaking-native-continuity"
continuity_anchor = "continuation-maps--breaking-smooth-recovery"
continuity_inputs = list(before[native_continuity]["needs"])
assert len(continuity_inputs) == 3
assert set(continuity_inputs) <= before_closure[continuity_anchor] | {continuity_anchor}
original_conditions = copy.deepcopy(before[local_fullness]["conditionalOn"])
assert len(original_conditions) == 3 and original_conditions[1]["node"] == native_continuity
redirected_conditions = copy.deepcopy(original_conditions)
redirected_conditions[1]["node"] = continuity_anchor
patches[local_fullness]["conditionalOn"] = redirected_conditions
redirects = {local_fullness: {native_continuity: continuity_anchor}}
continuity_binding = {
    "consumer": local_fullness, "retiredProducer": native_continuity,
    "replacementAnchor": continuity_anchor, "inputs": continuity_inputs,
    "hypothesis": original_conditions[1]["hypothesis"],
    "hypothesisSha256": sha(original_conditions[1]["hypothesis"].encode()),
    "construction": (
        "The same coherent correction states are continuous in the original local source "
        "trivializations; the same equation family's physical readout is continuous into "
        "C(Square,M); smooth recovery identifies the same literal native maps. Compose "
        "these continuous maps on R>=N and restrict to the original later ray. The anchor "
        "and its prerequisite closure contain all three inputs: smoothness alone is not "
        "claimed to imply parameter continuity."
    ),
    "conditionalStatusAndEntireHypothesisPreserved": True, "newHypothesis": False,
    "review": str(HERE / "reconciled-mathematical-review.md"),
}

# Predict the unchanged helper's local transitive reduction, protecting its exact
# conditional anchors. This determines counts from actual compatible main.
projected = copy.deepcopy(before)
for key in RETIRED:
    del projected[key]
for key, fields in patches.items():
    projected[key].update(copy.deepcopy(fields))
expanded_closure = closures(projected)
for key in patches:
    node = projected[key]
    protected = {c["node"] for c in node.get("conditionalOn", [])}
    node["needs"] = [dep for dep in node["needs"] if dep in protected or not any(
        dep in expanded_closure[other] for other in node["needs"] if other != dep)]
TARGET = counts(projected, True)
assert TARGET["nodes"] == len(before) - 13
assert TARGET["open"] == counts(before)["open"] - 13
assert TARGET["proved"] == counts(before)["proved"]
assert TARGET["conditional"] == counts(before)["conditional"]
if BASE == REVIEWED:
    assert TARGET == REVIEWED_AFTER
projected_closure = closures(projected)
assert all(projected_closure[k] == before_closure[k] - RETIRED for k in projected)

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

operator = "continuation-maps"
operator_consumers = sorted(k for k, n in before.items() if operator in n["needs"])
assert len(operator_consumers) == 9
operator_binding = {
    "id": "canonical-continuation-operator", "kind": "derived-definition",
    "retiredProducer": operator,
    "inputs": expand(operator),
    "originalInputs": before[operator]["needs"],
    "originalSelectedWitnesses": before[operator]["witnesses"],
    "consumers": operator_consumers,
    "inputCarrier": "I_K: the original full native input chord carrier at s -> +infinity",
    "outputCarrier": "O_K: the original full native output chord carrier at s -> -infinity",
    "zeroDimensionalCarrier": "Z_K(x,y): the ENTIRE original native index-zero fibre for x in I_K and y in O_K",
    "matrix": "M_K(y,x) = sum (u in Z_K(x,y)), originalWeight_K(u)",
    "construction": (
        "Use Fintype.ofFinite on the already finite entire carriers. Set Phi_K : "
        "(I_K -> field) ->_linear[field] (O_K -> field) := M_K.mulVecLin. "
        "Output rows and input columns may have different carrier types. The map is "
        "defined once for each original selected K and supplied unchanged to all nine "
        "consumers. Preserve the original full paths, endpoint labels, parameter, "
        "character and installed compact/moving native weights."
    ),
    "pinnedDefinition": "Mathlib/LinearAlgebra/Matrix/ToLin.lean: Matrix.mulVecLin",
    "mathlibRevision": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
    "matrixConventionTemplate": "JainFirst/Pairwise/FiniteStageCountEndpoint.lean: StageCounts.matrixOver/differentialOver",
    "newHypothesis": False, "newGeometricChoice": False, "chainMapLawClaimed": False,
    "review": str(HERE / "reconciled-mathematical-review.md"),
}
for key in operator_consumers:
    assert set(operator_binding["inputs"]) <= projected_closure[key]

review_text = """# Thirteen deductions on the original selected data

The independent review baseline is 9be8d8d1fdd271c2bebccd57bb9890de8c01b5ec:
751 actions, 610 Formalized, 131 Open, 10 Conditional and 2008 arrows. Three
independent audits checked thirteen additional retirements, giving 738 actions,
610 Formalized, 118 Open, 10 Conditional and 1898 arrows. The migration may preserve
later disjoint progress only after the explicit semantic compatibility checks.
The actual before/after counts and immutable integration base are recorded in
reconciled-validation.json. Every surviving prerequisite closure is unchanged
except deletion of the thirteen retired IDs. No Lean compilation is claimed.

Five of the earlier published fifteen retirements already landed in PR233.
The remaining ten and the three further deductions below receive credit here.
PR238, PR239 and PR240, including their proof-status changes and original evidence,
are preserved. Their progress receives no duplicate credit.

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
remain prerequisites of all 91 surviving former selector descendants at the
reviewed baseline. Their actual identities are checked again on compatible main.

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

## The original continuation operator is its finite weighted matrix

Fix the original selected K and retain its full native input carrier I_K and
output carrier O_K. In the native source convention the input is at the positive
end and the output at the negative end. For x in I_K and y in O_K let Z_K(x,y)
be the ENTIRE original native index-zero fibre, with the original native weight.
Define M_K(y,x) as the sum of those weights, and Phi_K := M_K.mulVecLin.
This is a rectangular matrix: the two full chord carriers need not be equal.

The pinned Mathlib Matrix.mulVecLin (ToLin.lean, revision fc4f59e) is exactly a
linear map (I_K -> field) -> (O_K -> field). FiniteStageCountEndpoint's
StageCounts.matrixOver/differentialOver uses the same output-row/input-column
function-module convention. Fintype.ofFinite only enumerates the already finite
full carriers; it neither selects a subset nor truncates the moduli space.
stageContinuationWeight and installedContinuationWeight provide the original
compact and moving coefficients, respectively. Their accepted attachment retains
the full paths, classes, labels and character.

Define this map once per original selected K and share that exact definition
with all nine consumers. The explicit derivedWitnessBindings record preserves
all six original selected-witness identifiers. No new parameter, endpoint
equivalence, gauge, chain-map law or square-carrier template is introduced.
Both downstream chain-map actions remain Open. The narrower construction in
NativeContinuationCountColumns is not used as a substitute for this full map.

## The fixed-K weighted boundary theorem is already available

The six existing inputs of transverse-test-image--continuation-boundary-count
supply the exact native compact Hausdorff one-manifold, its literal I plus B
carrier and finite full allowed-breaking boundary. FaceCollars.exists_compactification
supplies first countability, an open native inclusion, boundary = range Sum.inr
and the equivalence between the same native convergence and boundary approach.

Class local constancy gives continuity of the original weight in the auxiliary
discrete topology on the SAME characteristic-two coefficient field. The retained
coherent class-addition input gives the equality for the SAME g_b,R beyond its
common threshold. Full tail coverage makes each approaching native sequence
eventually belong to that same tail. Original sewing, the autonomous continuation
weight attachment and installed moving-weight readbacks then identify the eventual
weight with the required product of the two original component weights.

Apply the accepted NativeCylindricalWeightedBoundary.
continuous_of_interior_and_boundary_sequences and then weight_sum_eq_zero.
Sum.inr is the original injective finite boundary enumeration. The resulting
identity is precisely the original weighted breaking sum, for every required
compact or moving selected problem and full outer chord pair. No new topology,
carrier, class, geometric boundary identification or weight adapter is required.

## Class addition is needed on boundary germs of the same collars

The original fixed-K coherent-class input gives the actual recovery equality
beyond a common later neck. The original H parameter-class input gives the
identity, composition and end-breaking equalities sufficiently near their faces,
on the same tau, c*, maps, full matched paths and labels. The sole consumer is
the homotopy weighted-boundary theorem. Restrict its SAME collars to these later
tails and smaller identity-face intervals. Finite full face carriers allow a
common threshold wherever needed. Restriction leaves the boundary germ and its
eventual weight unchanged.

The retired broken-class action only assembles these already specified equalities.
No equality on every arbitrary unshrunk collar is asserted. Actual homotopies
from recovery maps to concatenations remain Open in the retained class-addition
producers. All six original inputs remain ancestors of the weighted-boundary
consumer; no new map, correction, component, class or threshold comparison is added.

## Preserve PR240's exact conditional continuity hypothesis

The accepted local-fullness proof is Conditional on three original hypotheses.
Its continuity hypothesis is retained byte-for-byte, in its original order.
Only its bookkeeping producer pointer moves from retired breaking-native-continuity
to breaking-smooth-recovery. The latter's own contract and prerequisite closure
contain ALL THREE inputs of the retired continuity deduction: smooth recovery,
coherent corrections, and equation continuity. Smoothness alone would not suffice.

The same selected states are continuous in the original local source
trivializations, and the same physical tube readout is continuous into the full
compactified-map space. Smooth recovery identifies those literal native maps.
Compose these continuous maps and restrict to the original later ray. This is
the exact retained hypothesis, with unchanged K, member, parameter, positive
weight, paths, boundary tracks, frames, phase and correction states. The derived
conditional-premise record names all three inputs and hashes the original full
hypothesis. The protected direct pointer contributes one explicit redundant edge;
this accounts for 1898 rather than 1897 arrows. Conditional status is unchanged.

## Geometry and source preservation

Only breaking-carrier-finite moves, by dy=691.92 at unchanged x, to the already
visually reviewed row below its two now-direct prerequisites. PR233's checked
energy application makes the former disc-physical-jets movement unnecessary;
preserve that node and every other surviving node, panel and viewport exactly.

All current accepted source fingerprints, surviving source checks, review bases,
peer audit packets, before-history archives and source/evidence additions remain
exact. The current node bindings are restricted only by the thirteen retirements.
The already reviewed 55-page TeX/PDF and all 118 reference
definitions/88 reading windows are reused without manuscript changes. All older
fifteen-cut reports continue to describe the valid historical 6ac/12c snapshot.
"""
review_text += "\nActual compatible integration base: " + BASE + ".\n"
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
    "laterPeerRetirementsPreserved": later_peer_retirements,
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
    "reviewBasis": review_basis, "conditionalProducerRedirects": redirects, "aliases": aliases,
    "metaPatch": {
        "derivedWitnessBindings": {
            **before_data["meta"].get("derivedWitnessBindings", {}),
            "homotopyRelativeParameter": binding,
            "canonicalContinuationOperator": operator_binding,
        },
        "derivedConditionalPremises": {
            **before_data["meta"].get("derivedConditionalPremises", {}),
            "continuationLocalFullnessContinuity": continuity_binding,
        },
    },
}
write(HERE / "reconciled-spec.json", spec)
write(HERE / "reconciled-patches.json", patch)
command("python3", str(HERE / "migrate_blueprint.py"),
        "--repo", ".", "--spec", str(HERE / "reconciled-spec.json"),
        "--patches", str(HERE / "reconciled-patches.json"), "--write",
        "--history", HISTORY, "--report", REPORT, "--audit-key", KEY,
        "--layout-note",
        "The user-authorized reconciled reduction removes thirteen additional Open deductions "
        "after preserving current accepted peer progress. Only breaking-carrier-finite moves to its reviewed row; "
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

before_counts = counts(before, True)
unfinished_before = before_counts["open"] + before_counts["conditional"]
unfinished_after = TARGET["open"] + TARGET["conditional"]
summary = f"""# Thirteen additional Open obligations removed

## Current result

Actual integration base: {BASE}. Independent review baseline: {REVIEWED}.

| Measure | Current main before this contribution | After this contribution |
|---|---:|---:|
| Active actions | {before_counts['nodes']} | {TARGET['nodes']} |
| Formalized | {before_counts['proved']} | {TARGET['proved']} |
| Open | {before_counts['open']} | {TARGET['open']} |
| Conditional | {before_counts['conditional']} | {TARGET['conditional']} |
| Open plus Conditional | {unfinished_before} | {unfinished_after} |
| Dependency arrows | {before_counts['edges']} | {TARGET['edges']} |

Exactly **13 Open actions are retired**, with no new action or status promotion.
These are thirteen fewer unfinished actions after accounting for every retained
producer and same-data attachment. All current peer progress is preserved.

The earlier published tree 6ac5648 validated fifteen retirements against 12c.
Five landed independently in PR233 before integration and receive no duplicate
credit. This contribution contains the remaining ten and three further deductions:
the canonical continuation operator, fixed-K weighted boundary cancellation and
the boundary-germ class-addition assembly. PR238 and PR239's independent cuts and
proofs remain intact. PR240's Open-to-Conditional local-fullness transfer is
preserved and is not counted as an eliminated unfinished action.

## The thirteen deductions

"""
summary += "\n".join("- " + chr(96) + key + chr(96) + ": " + reasons[key] for key in sorted(RETIRED))
summary += """

## Exact scope and selected data

Every surviving statement, assumption, selected witness, status and source list
is unchanged. Each surviving prerequisite closure is exactly its current-main
closure with the thirteen retired IDs removed. Original records and source
contracts are archived before rewiring. The only conditional pointer change is
the independently reviewed PR240 continuity anchor: its entire hypothesis,
order and Conditional status remain exact, with all three original producers
retained in the replacement anchor's closure.

The analytic sections, actual Fredholm and surjectivity constructions, relative
open native charts, correction families, physical equations, endpoint estimates,
class/index bookkeeping, energy conservation and full coverage remain explicit.
The consumer proofs still need direct theorem applications and record-assembly
terms. These are proof-route reductions through existing results and explicit
definitions; this contribution does not claim thirteen newly compiled native
construction theorems. The full Jain theorem remains Open.

One common c* is selected once for the entire original relative family inside
its preassigned ball. The countable cover uses the jointly OPEN native
neighborhood homeomorphisms; smooth residuals or zero/PDE equivalence alone
are insufficient. The actual native realization remains an Open input.
All original analytic inputs reach all 91 former selector descendants at
the review baseline, with the actual integration checked separately.

One canonical Phi_K is defined for each original selected K and shared among
all nine consumers. Its rectangular matrix uses output rows and input columns,
the full native index-zero fibres and the unchanged original weights. Native
input is the positive end; output is the negative end. No geometric choice,
subset, reindexing, gauge or chain-map identity is added.

The class-addition shortcut concerns boundary germs of the same actual collars.
Restriction to the original later thresholds or smaller identity interval
does not alter the limiting maps, labels, c*, tau, full matched chords or weights.
No equality on every arbitrary unshrunk collar is claimed.

## Paper and external reuse

The reviewed 55-page manuscript gives the uniform-map estimate, fixed class
tolerance, punctured-collar and composition-energy deductions. The abstract
includes regularity and compactness in the finite-count argument. The cochain
space and strip-counting operator are defined before the square-zero identity,
and Floer cohomology afterwards. Endpoint transpose and Hamiltonian sign
conventions are stated explicitly.

final-manuscript-build-review.json records three successful compilation passes,
no undefined references/citations or overfull boxes, 88 reading anchors and
visual review. The exact TeX/PDF and all 118 reference definitions are reused;
current surviving node bindings are preserved.

external-reuse.md compares pinned DeepMind formal-papers, TauCeti,
FormalCommons symplectic-geometry and Damian sources, including the required
native-boundary, topology, class, energy and selected-witness adapters.
No unimported external result receives reduction credit. The useful generic
results are already in the accepted dependency closure; no dependency upgrade
is needed.

## Preservation and validation

The migration starts from actual compatible main, retains every current peer
packet, original evidence file and production source, and runs the unchanged
migration helper and blueprint builder. The compatibility gate freezes the
reviewed mathematical interfaces, exact source bytes and pins, paper and
reference definitions. Unknown new consumers or exact references to retired
IDs require a separate review.

Only the previously reviewed breaking-carrier-finite node offset remains.
Its two incoming arrows are routed around existing nodes; other node positions,
panels and viewport are preserved. The now-unnecessary disc-node offset is omitted.

reconciled-mathematical-review.md contains the exact deductions.
reconciled-validation.json binds all graph, source, witness, conditional-premise,
geometry and manuscript checks to the actual immutable integration base.
Earlier final-spec/final-validation reports are historical evidence for the
successful fifteen-cut publication against 12c.
"""
summary += "\nHosted reconciliation and unchanged build: " + RUN_URL + "\n"
(HERE / "reconciled-summary.md").write_text(summary)

# Archive each old count paragraph, then replace it with one current statement.
# Preserve all subsequent peer contribution prose and its historical links.
prior_paragraphs = ["# Count paragraphs before this integration", ""]
for name, link in [
    ("README.md", "blueprint/evidence/proof-reduction-abd9/reconciled-summary.md"),
    ("blueprint/README.md", "evidence/proof-reduction-abd9/reconciled-summary.md"),
    ("leftover_plan.md", "blueprint/evidence/proof-reduction-abd9/reconciled-summary.md"),
]:
    value = Path(name).read_text()
    marker = "The active blueprint has **"
    assert value.count(marker) == 1, (name, "Unreviewed status paragraph structure")
    start = value.index(marker)
    end = value.index("\n\n", start)
    prior_paragraphs += ["## " + name, "", value[start:end], ""]
    leading = (
        f"The [thirteen-obligation reduction]({link}) removes **13 additional Open obligations: "
        f"{before_counts['open']} → {TARGET['open']}**, while preserving current parallel progress. "
        f"The active blueprint has **{TARGET['nodes']} actions and {TARGET['edges']} arrows: "
        f"{TARGET['proved']} Formalized, {TARGET['open']} Open and {TARGET['conditional']} Conditional**. "
        f"Total unfinished work decreases **{unfinished_before} → {unfinished_after}**. "
        "No action is added or promoted. All surviving mathematical contracts and selected "
        "witnesses are retained, including PR240's exact conditional continuity hypothesis. "
        "The revised 55-page manuscript and its reading windows accompany the active reduction."
    )
    if name == "blueprint/README.md":
        leading += (" The [complete source audit](evidence/complete-source-audit.json) "
                    "retains the current source evidence and final-proof dependencies.")
    value = value[:start] + leading + value[end:]
    Path(name).write_text(value)
(HERE / "reconciled-prior-count-summaries.md").write_text("\n".join(prior_paragraphs) + "\n")

folder_readme = HERE / "README.md"
folder_readme.write_text(
    "# Current thirteen-obligation integration\n\n"
    f"See [reconciled-summary.md](reconciled-summary.md): **13 additional Open retirements, "
    f"{before_counts['open']} → {TARGET['open']}**, preserving every current peer contribution. "
    "The earlier fifteen-cut report is a valid historical snapshot; five of its cuts "
    "landed independently before this integration. Three further deductions are included here.\n\n"
    "## Earlier reviewed snapshots\n\n" + folder_readme.read_text()
)

# Route only the two moved-carrier incoming edges, preserving all other geometry.
route_spec = importlib.util.spec_from_file_location("reviewed_carrier_routes", HERE / "carrier-routes.py")
route_module = importlib.util.module_from_spec(route_spec)
route_spec.loader.exec_module(route_module)
route_audit = route_module.reroute_carrier_incoming(Path("."))
assert route_audit["nodeCount"] == TARGET["nodes"] and route_audit["edgeCount"] == TARGET["edges"]
layout_lock_path = Path("blueprint/frozen.lock.json")
layout_lock = json.loads(layout_lock_path.read_text())
assert layout_lock["files"]["frozen_layout.json"] == route_audit["beforeSha256"]
layout_lock["files"]["frozen_layout.json"] = route_audit["afterSha256"]
write(layout_lock_path, layout_lock)

# Refresh migration fingerprints for the reviewed reference and arrow-route attachment.
migration = json.loads(Path(REPORT).read_text())
for name in migration["outputSha256"]:
    migration["outputSha256"][name] = sha(Path(name).read_bytes())
migration["manuscriptReferenceUpdate"] = {
    "sourceCommit": SOURCE, "paperSha256": PAPER_HASHES,
    "currentPeerNodeBindingsRetained": True,
    "referenceDefinitions": 118, "reviewedReadingAnchors": 88,
}
migration["explicitArrowRoutes"] = {
    "audit": str(HERE / "live-main-carrier-route-audit.json"),
    "changedEdgeCount": 2, "sourceSha256": sha(ROUTE_SCRIPT),
    "allOtherGeometryPreserved": True,
}
write(REPORT, migration)
command("python3", "blueprint/build.py")

after_data = json.loads(Path("blueprint/milestones.json").read_text())
after = {n["id"]: n for n in after_data["nodes"]}
assert set(after) == set(before) - RETIRED
assert counts(after, True) == TARGET
after_closure = closures(after)
allowed_node_changes = {"needs", "evidence", "sources", "mathReferences", "mathContext", "mathReferenceNote", "conditionalOn"}
for key, node in after.items():
    for field in set(node) | set(before[key]):
        if field not in allowed_node_changes:
            assert node.get(field) == before[key].get(field), (key, field)
    assert after_closure[key] == before_closure[key] - RETIRED, key
    expected_conditions = redirected_conditions if key == local_fullness else before[key].get("conditionalOn")
    assert node.get("conditionalOn") == expected_conditions, ("Conditional hypothesis changed", key)
assert after_closure[after_data["meta"]["proofRoot"]] | {after_data["meta"]["proofRoot"]} == set(after)
descendants = [k for k in after if selector in before_closure[k]]
assert set(descendants) == {k for k in reviewed if k not in RETIRED and selector in reviewed_closure[k]}
assert len(descendants) == 91
for key in descendants:
    assert set(analytic_inputs + cover_inputs) <= after_closure[key]
assert after_data["meta"]["derivedWitnessBindings"]["homotopyRelativeParameter"] == binding
assert after_data["meta"]["derivedWitnessBindings"]["canonicalContinuationOperator"] == operator_binding
assert after_data["meta"]["derivedConditionalPremises"]["continuationLocalFullnessContinuity"] == continuity_binding
for key in operator_consumers:
    assert set(operator_binding["inputs"]) <= after_closure[key]
assert set(continuity_inputs) <= after_closure[continuity_anchor] | {continuity_anchor}
assert continuity_anchor in after[local_fullness]["needs"]

audit_name = "blueprint/" + before_data["meta"]["sourceAudit"]
old_audit, audit = read(BASE, audit_name), json.loads(Path(audit_name).read_text())
assert audit["sourceSha256"] == old_audit["sourceSha256"]
assert len(audit["sourceSha256"]) >= 3165
for key, value in old_audit.items():
    if key not in {"activeContracts", "activeNodeCount", "activeEdgeCount", "statusCounts"}:
        assert audit[key] == value
for key, value in before_data["meta"].items():
    if key not in {"aliases", "derivedWitnessBindings", "derivedConditionalPremises", "scope"}:
        assert after_data["meta"].get(key) == value, ("Existing peer metadata changed", key)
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
all_peer_changes = git("diff", "--name-only", OLD_BASE, BASE).splitlines()
peer_evidence_paths = [name for name in all_peer_changes if name.startswith((
    "docs/", "ci/", "tools/", "JainFirst/", "blueprint/atomic/history/", "blueprint/pruning/"
)) or (name.startswith("blueprint/evidence/") and name != audit_name)]
assert not git("diff", "--name-only", BASE, "--", *peer_evidence_paths)
for name in copied:
    if name != str(HERE / "README.md"):
        assert Path(name).read_bytes() == raw(SOURCE, name), name
for prefix in ["JainFirst", "tools", "ci", "docs", ".github", "lean-toolchain", "lake-manifest.json", "lakefile.toml", "AGENTS.md"]:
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
assert sha(Path("blueprint/frozen_layout.json").read_bytes()) == route_audit["afterSha256"]

validation = {
    "status": "pass", "baseline": BASE, "previousReviewedFeature": SOURCE,
    "previousReviewedTree": SOURCE_TREE, "run": RUN_URL,
    "beforeCounts": counts(before, True), "afterCounts": TARGET,
    "retiredOpen": sorted(RETIRED), "overlapAlreadyRetiredByPR233": sorted(OVERLAP),
    "otherPeerRetirementsPreserved": sorted(PEER_ONLY),
    "laterPeerRetirementsPreserved": later_peer_retirements,
    "ownNetDecreaseInUnfinishedActions": unfinished_before - unfinished_after,
    "newActions": 0, "statusPromotions": 0,
    "survivingContractsAndPrerequisiteClosuresPreserved": True,
    "allCurrentSourceFingerprintsPreserved": len(audit["sourceSha256"]),
    "peerFilesPreservedByteExactly": peer_preserved,
    "reviewedPR233Commit": PEER233,
    "allCurrentPeerEvidencePathsPreserved": peer_evidence_paths,
    "semanticReviewBaseline": REVIEWED,
    "compatibleMainChanges": compatible_main_changes,
    "protectedInterfaceCount": len(footprint),
    "compatibleMainGate": (
        "Current main descends the reviewed baseline. All13 target records/ancestor sets, "
        "all reviewed ancestor/consumer/selected-witness interfaces and prerequisites, "
        "every reviewed actual source byte and regular-file mode, pins, validators, "
        "manuscript and reference definitions are frozen. No changed instruction, new "
        "consumer or unknown exact retired-ID reference is permitted. Current source "
        "tables, peer packets and all surviving prerequisite closures are preserved."
    ),
    "currentOriginalRecordsArchived": len(history["nodes"]),
    "singleCommonRelativeParameterRetained": True,
    "formerSelectorDescendantsRetainingAllInputs": len(descendants),
    "canonicalContinuationOperatorConsumers": operator_consumers,
    "canonicalContinuationOperatorBinding": operator_binding,
    "conditionalContinuityPremise": continuity_binding,
    "conditionalHypothesisTextsAndOrderPreserved": True,
    "layoutOffsets": spec["layoutAdjustments"],
    "otherNodesPanelsAndViewportUnchanged": True,
    "explicitCarrierArrowRouteAudit": str(HERE / "live-main-carrier-route-audit.json"),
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
allowed_core = {
    "README.md", "leftover_plan.md", "blueprint/README.md", "blueprint/archived.html",
    "blueprint/atomic/catalogue.json", "blueprint/atomic/decisions.json", "blueprint/atomic/manifest.json",
    "blueprint/dependency_graph.svg", audit_name, "blueprint/frozen.json", "blueprint/frozen.lock.json",
    "blueprint/frozen_layout.json", "blueprint/index.html", "blueprint/layout_areas.json",
    "blueprint/math-references.json", "blueprint/milestones.json", *PAPER_HASHES,
}
assert all(name in allowed_core | set(copied) | {HISTORY, REPORT}
           or name.startswith(str(HERE) + "/") for name in changed), changed
command("git", "diff", "--cached", "--check")
assert not git("diff", "--name-only")
assert remote("main") == BASE, "Main changed during reconciliation; hold publication for review"
assert remote(BRANCH) == SOURCE, "Feature changed during reconciliation"
tree = git("write-tree")
command("git", "config", "user.name", "github-actions[bot]")
command("git", "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
commit = git("commit-tree", tree, "-p", BASE, "-p", SOURCE,
             "-m", "proof: remove thirteen further Open obligations and preserve parallel progress")
command("git", "push", "origin", commit + ":refs/heads/" + BRANCH)
assert remote(BRANCH) == commit
receipt = {**validation, "commit": commit, "tree": tree,
           "featureBranch": BRANCH, "changedPaths": changed}
print(json.dumps(receipt, indent=2), flush=True)
summary_file = os.environ.get("GITHUB_STEP_SUMMARY")
if summary_file:
    with open(summary_file, "a") as stream:
        stream.write("# Thirteen fewer Open obligations\n\n")
        stream.write("Published commit " + commit + ", tree " + tree + ".\n\n")
        stream.write(f"Open {before_counts['open']} to {TARGET['open']}; Formalized "
                     f"{TARGET['proved']} and Conditional {TARGET['conditional']} unchanged. "
                     f"Unfinished {unfinished_before} to {unfinished_after}. "
                     "Five prior overlaps receive no duplicate credit.\n\n")
        stream.write(RUN_URL + "\n")

