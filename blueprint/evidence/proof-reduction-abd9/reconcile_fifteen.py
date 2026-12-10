"""Publish fifteen reviewed blueprint deductions; preserve the current public manuscript."""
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
REVIEWED = "21ca3137619885117cfc1190e93abbbeec0471dd"
ACCEPTED_PEER_BASE = "5407699b889da9a8896fc87f6ba8559024d188ba"
BASE = REVIEWED
OLD_BASE = "12c328d9fde7d002071c04dbacc8672493899ad8"
SOURCE = "6ac564811bd5301d84e4b1e0ff70f1837b67c95c"
SOURCE_TREE = "df7581250f3bc23a69fba7481395620ccc165696"
BRANCH = "codex/proof-reduction-20261210-abd9"
HERE = Path("blueprint/evidence/proof-reduction-abd9")
HISTORY = "blueprint/atomic/history/v2-obligation-reduction-abd9-reconciled-before.json"
REPORT = "blueprint/evidence/v2-obligation-reduction-abd9-reconciled-migration.json"
KEY = "v2ObligationReductionAbd9Reconciled"
REVIEWED_BEFORE = {"nodes": 748, "proved": 610, "open": 128, "conditional": 10, "edges": 2019}
REVIEWED_AFTER = {"nodes": 733, "proved": 610, "open": 113, "conditional": 10, "edges": 1875}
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
    "continuation-maps--breaking-carrier-finite",
    "collar-coverage--disc-value-uniqueness",
}
assert len(RETIRED) == 15
ADDITIONAL_TWO = {
    "continuation-maps--breaking-carrier-finite",
    "collar-coverage--disc-value-uniqueness",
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
        "63c5fdce4fa3d0c79533dab36b26072ad22fa229257c98acdb7dcdda53d7ab66",
    "paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf":
        "bf128505b1c860bb034d65a3a11ada7b6ab01a3467cea9053d56a99da4579a0f",
}
SCRIPT = Path(__file__).read_bytes()
ASSET_DIR = Path(__file__).resolve().parent
COFINAL_REVIEW = (ASSET_DIR / "fifteen-mathematical-review.md").read_bytes()
ADDITIONAL_REVIEWS = {name: (ASSET_DIR / name).read_bytes() for name in (
    "additional-breaking-finiteness-review.md", "additional-disc-uniqueness-review.md")}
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

# This publication contains only blueprint changes and reviews of public contracts.
# The current public TeX/PDF and reference definitions remain byte-identical.
# No prepared manuscript, manuscript-edit script, patch, asset bundle or PDF is loaded.

# Reconcile only against a descendant whose changes are disjoint from the reviewed
# mathematical interfaces. Preserve its entire tree before applying the deductions.
BASE = remote("main")
assert remote(BRANCH) == SOURCE, "Feature branch moved"
command("git", "fetch", "origin", BASE, SOURCE, OLD_BASE, PEER233, REVIEWED, ACCEPTED_PEER_BASE)
command("git", "merge-base", "--is-ancestor", REVIEWED, BASE)
command("git", "merge-base", "--is-ancestor", ACCEPTED_PEER_BASE, BASE)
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
PASSIVE_GENERIC = {
    "generic-topology--escape-from-unique-limits",
    "generic-topology--compact-path-arcs",
}
PASSIVE_FIELDS = {"status", "files", "evidence"}
def without(mapping, excluded):
    return {key: value for key, value in mapping.items() if key not in excluded}
passive_promotions = {}
for key in sorted(PASSIVE_GENERIC):
    a, b = reviewed[key], before[key]
    assert key not in RETIRED and a["status"] == "open"
    assert a["needs"] == b["needs"] == []
    assert not a.get("witnesses") and not b.get("witnesses")
    assert not a.get("conditionalOn") and not b.get("conditionalOn")
    if b == a:
        continue
    assert b["status"] == "proved", ("Invalid passive transition", key)
    assert without(b, PASSIVE_FIELDS) == without(a, PASSIVE_FIELDS), ("Passive theorem contract changed", key)
    assert isinstance(b["files"], list) and all(isinstance(p, str) for p in b["files"])
    assert isinstance(b["evidence"], str)
    passive_promotions[key] = {
        "from": "open", "to": "proved",
        "changedFields": sorted(field for field in PASSIVE_FIELDS if a.get(field) != b.get(field)),
        "creditToThisReduction": False,
    }
contract_fields = ("id", "title", "group", "statement", "assumptions", "status", "witnesses", "conditionalOn", "evidence", "files", "needs")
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
    if key in PASSIVE_GENERIC:
        continue  # Entire original card was checked above, including all unknown fields.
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
assert len(reviewed_audit["sourceSha256"]) == 3192
accepted_peer_audit = read(ACCEPTED_PEER_BASE, audit_name)
assert len(accepted_peer_audit["sourceSha256"]) == 3194
for name, fingerprint in accepted_peer_audit["sourceSha256"].items():
    assert before_audit["sourceSha256"].get(name) == fingerprint, ("Accepted peer source changed", name)
tracked_modes = {entry.split("\t", 1)[1]: entry.split(" ", 1)[0]
                 for entry in git("ls-files", "-s", "-z").split("\0") if entry}
reviewed_modes = {entry.split("\t", 1)[1]: entry.split(" ", 1)[0]
                  for entry in git("ls-tree", "-r", "-z", REVIEWED).split("\0") if entry}
for name, fingerprint in reviewed_audit["sourceSha256"].items():
    assert before_audit["sourceSha256"].get(name) == fingerprint, ("Reviewed source changed", name)
    assert tracked_modes.get(name) in {"100644", "100755"}, ("Reviewed source is not a regular tracked file", name)
    assert tracked_modes[name] == reviewed_modes.get(name), ("Reviewed source mode changed", name)
    assert not Path(name).is_symlink() and sha(Path(name).read_bytes()) == fingerprint, name
for name, fingerprint in before_audit["sourceSha256"].items():
    assert tracked_modes.get(name) in {"100644", "100755"}, ("Current source is not a regular tracked file", name)
    assert not Path(name).is_symlink() and sha(Path(name).read_bytes()) == fingerprint, name
reviewed_refs, before_refs = read(REVIEWED, "blueprint/math-references.json"), read(BASE, "blueprint/math-references.json")
PAPER_PAGES = before_refs["sources"]["manuscript"]["pages"]
assert PAPER_PAGES == 54
assert reviewed_refs["references"] == before_refs["references"], "Manuscript reference definitions changed"
assert reviewed_refs["sources"] == before_refs["sources"], "Reviewed reference sources changed"
for key in footprint:
    a, b = reviewed_refs["nodes"][key], before_refs["nodes"][key]
    if key in passive_promotions:
        assert without(a, {"note"}) == without(b, {"note"}), ("Passive reference contract changed", key)
        assert isinstance(b.get("note"), str)
    else:
        assert a == b, ("Reviewed reference binding changed", key)
assert not ({"homotopyRelativeParameter", "canonicalContinuationOperator", "discCofinalCollars", "continuationCofinalCollars"} &
            set(before_data["meta"].get("derivedWitnessBindings", {})))
assert "continuationLocalFullnessContinuity" not in before_data["meta"].get("derivedConditionalPremises", {})
later_peer_retirements = sorted(set(old) - set(before) - OVERLAP - PEER_ONLY)

# Copy only this campaign's already public historical reviews. Do not copy paper assets.
copied = git("ls-tree", "-r", "--name-only", SOURCE, "--", str(HERE)).splitlines()
copied += [
    "blueprint/atomic/history/v2-obligation-reduction-abd9-before.json",
    "blueprint/atomic/history/v2-obligation-reduction-abd9-final-before.json",
    "blueprint/evidence/v2-obligation-reduction-abd9-migration.json",
    "blueprint/evidence/v2-obligation-reduction-abd9-final-migration.json",
]
for name in copied:
    value = raw(SOURCE, name)
    target = Path(name)
    assert not target.exists(), name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(value)
(HERE / "reconcile_fifteen.py").write_bytes(SCRIPT)
for name, content in ADDITIONAL_REVIEWS.items():
    (HERE / name).write_bytes(content)
for name, expected in PAPER_HASHES.items():
    assert sha(Path(name).read_bytes()) == expected

prior_spec = json.loads((HERE / "final-spec.json").read_text())
prior_patches = json.loads((HERE / "final-patches.json").read_text())
assert set(prior_spec["retireOpen"]) == (RETIRED - NEW_THREE - ADDITIONAL_TWO) | OVERLAP
reasons = {key: prior_patches["retirementReasons"][key] for key in sorted(RETIRED - NEW_THREE - ADDITIONAL_TWO)}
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
reasons["collar-coverage--disc-collar"] = (
    "Use the SAME raw scale family in the original class-B/full-index-two stratum "
    "identified by ConsumerD032. Accepted scale-frame continuity and native real charts "
    "give a continuous raw curve and first countability. Accepted same-sequence interior "
    "identification and uniqueness give Hausdorffness; the separately retained raw-disc "
    "full convergence excludes interior subsequential limits. Apply the retained "
    "escape and proper-ray inputs. Restrict that one cofinal ray and use reciprocalNeckHomeomorph "
    "in its NEW coordinate. Fill ClassFibreCollar directly using the literal old strips, "
    "unary readback and original quotient identities. No ambient StripModuli openness, "
    "physical-scale injectivity, continuous old-time selector or new relative-chain cap is assumed."
)
reasons["continuation-maps--breaking-collar"] = (
    "At the SAME raw recoveries, the accepted retained-index-one real-coordinate theorem "
    "gives an open union of full native real charts. Raw physical jets and energy give "
    "the broken reading; native_limit_unique excludes a simultaneous interior limit "
    "in this same topology. Apply the retained generic escape and proper-ray "
    "inputs. Choose one gamma/theta family for the original K/C and finite breaking "
    "carrier. Transport its literal points through the existing native homeomorphisms "
    "and apply faceCollarsOfOpenEmbedding. The chart reads g at rho_b(1/t), with "
    "the reciprocal in the NEW ray coordinate. Physical estimates stay at the original "
    "neck. Full native coverage and compactification remain explicit inputs downstream."
)
reasons["continuation-maps--breaking-carrier-finite"] = (
    "Keep both original breaking tags and every full middle chord. The negative tag is "
    "the dependent sum of the full native index-zero K fibre times the original isolated "
    "negative-end carrier; the positive tag has the opposite component order. The six "
    "existing prerequisites give every factor, including empty stages, self/cross pairs, "
    "both cylindrical profiles, compact ends and exact final-frame transports. Apply "
    "the pinned Finite instances for products, dependent sums and sums to these same "
    "carriers. No representative, finite subset, geometric adapter or new selection is used."
)
reasons["collar-coverage--disc-value-uniqueness"] = (
    "Apply the accepted measured two-state remainder estimate to the same candidate y "
    "and zero in W's actual regional completed source. It gives norm(R(y)) <= "
    "2*K*v(y)*norm(y) without a small-source-norm premise. With the original inverse "
    "bound M >= 0 choose nu=min(r/2,1/(4*max(M,1)*K)) and apply "
    "Polygon.Close.norm_le_of_zero_of_apriori with Gamma=0 and kappa=2*K, obtaining "
    "norm(y) <= 2*M*norm(F(0)). Existing same-norm centre-residual decay and the fixed "
    "finite node assignment put every such y inside C's original rho-ball below one "
    "common later scale. C's unchanged uniqueness clause identifies y with its original "
    "correction. Retain the same W, C, inverse, M, norm, phase, node and physical map."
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
    assert not any(c["node"] in RETIRED for c in node.get("conditionalOn", [])), key
assert len(patches) == 32
assert not (set(patches) & PASSIVE_GENERIC)
redirects = {}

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
assert TARGET["nodes"] == len(before) - len(RETIRED)
assert TARGET["open"] == counts(before)["open"] - len(RETIRED)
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

disc_collar = "collar-coverage--disc-collar"
continuation_collar = "continuation-maps--breaking-collar"
disc_collar_consumers = sorted(k for k, n in before.items() if disc_collar in n["needs"])
continuation_collar_consumers = sorted(k for k, n in before.items() if continuation_collar in n["needs"])
assert disc_collar_consumers == sorted([
    "collar-coverage--disc-coverage", "collar-coverage--parameter-full-convergence"])
assert continuation_collar_consumers == sorted([
    "continuation-maps--breaking-coverage", "continuation-maps--boundary-gluing"])
generic_inputs = {
    "generic-topology--compact-path-arcs", "generic-topology--proper-ray",
    "generic-topology--escape-from-unique-limits",
}
new_peer_actions = generic_inputs | {"collar-coverage--disc-raw-full-convergence"}
peer_input_status = {key: before[key]["status"] for key in sorted(new_peer_actions)}
assert all(peer_input_status[key] == "open" for key in new_peer_actions - PASSIVE_GENERIC)
assert all(peer_input_status[key] in {"open", "proved"} for key in PASSIVE_GENERIC)
disc_collar_binding = {
    "retiredProducer": disc_collar, "kind": "derived-selected-family",
    "inputs": expand(disc_collar), "consumers": disc_collar_consumers,
    "originalScope": (
        "The same Q, every ordinary stage including empty and the same local datum S; "
        "one original correction C and its full tagged face carrier, original positive "
        "weight, relative-chain cap, nodes, marked discs, full chords and source gauges."
    ),
    "rawCurve": "c_f(t) = [g_f,epsilon0/(t+1)] in the ORIGINAL class-B/full-index-two quotient stratum",
    "choice": (
        "Choose epsilon0 strictly below the original common thresholds. Choose ONCE the "
        "whole tuple (gamma_f, theta_f, exact cofinal-tail proofs, bounded-prefix and "
        "divergent-sequence readbacks) supplied by the retained proper-ray input, for "
        "each original face. Use this same family in both downstream consumers."
    ),
    "chart": "u in (0,1) maps to gamma_f(1/u), represented by the literal original strip g_f,epsilon0/(theta_f(1/u)+1)",
    "construction": (
        "Construct ClassFibreCollar directly in D_Q.OneDimensionalPolygons B through "
        "ConsumerD032, unaryConfigurationOfStrip and their exact same-point readbacks. "
        "Do not invoke ofStrip or assume ambient StripModuli openness. The record "
        "requires no continuity of the chosen physical representatives."
    ),
    "physicalEstimates": "All source derivatives, decay bounds, classes and weights remain at the original epsilon; theta is only pointwise.",
    "newHypothesis": False, "newGeometricCorrectionFamily": False,
    "genericInputsPreserved": True,
    "genericInputStatuses": {key: before[key]["status"] for key in sorted(generic_inputs)},
    "nativeExclusionPremiseStillRequired": True,
    "rawDiscFullConvergenceRemainsOpen": True,
    "review": str(HERE / "reconciled-mathematical-review.md"),
}
continuation_collar_binding = {
    "retiredProducer": continuation_collar, "kind": "derived-selected-family",
    "inputs": expand(continuation_collar), "consumers": continuation_collar_consumers,
    "originalScope": "The original selected K, correction C, phases, positive weight, full endpoints and finite tagged breaking carrier.",
    "rawCurve": "c_b(t) = g_b,N_*+t in the open union of the SAME native real-coordinate sources",
    "choice": (
        "Choose ONCE a common N_* covering the original correction, recovered-index-one "
        "and class-addition thresholds, restricting the SAME C. Choose ONCE the entire "
        "gamma_b/theta_b cofinal-ray tuple supplied by the retained proper-ray input. "
        "Set the physical neck readback rho_b(r)=N_*+theta_b(r), and "
        "share this exact family between breaking-coverage and boundary-gluing."
    ),
    "chart": "u maps to gamma_b(1/u)=g_b,rho_b(1/u), with the reciprocal in the NEW ray coordinate",
    "construction": (
        "Use the accepted full-native real charts at the same retained index-one states, "
        "raw jets/energy and native_limit_unique, the retained generic escape/proper-ray "
        "inputs, the original native homeomorphisms and faceCollarsOfOpenEmbedding."
    ),
    "physicalEstimates": "All derivatives and quantitative estimates are evaluated at original rho_b(r); no continuity of theta or physical-neck injectivity is required.",
    "newHypothesis": False, "newGeometricCorrectionFamily": False,
    "genericInputsPreserved": True,
    "genericInputStatuses": {key: before[key]["status"] for key in sorted(generic_inputs)},
    "nativeExclusionPremiseStillRequired": True,
    "nativeCoverageAndCompactificationRemainOpen": True,
    "review": str(HERE / "reconciled-mathematical-review.md"),
}
for selected_binding in (disc_collar_binding, continuation_collar_binding):
    for key in selected_binding["consumers"]:
        assert set(selected_binding["inputs"]) <= projected_closure[key]
        assert generic_inputs <= projected_closure[key]

(HERE / "reconciled-mathematical-review.md").write_bytes(COFINAL_REVIEW)
review_basis = unique(prior_patches["reviewBasis"] + [str(HERE / "reconciled-mathematical-review.md")]
                      + [str(HERE / name) for name in ADDITIONAL_REVIEWS])
spec = {
    "schema": 1, "date": "2026-12-10", "baseline": BASE,
    "baselineCounts": counts(before),
    "reviewedTargetCounts": {k: v for k, v in TARGET.items() if k != "edges"},
    "retireOpen": sorted(RETIRED), "retireProved": [], "promoteOpen": [],
    "promoteConditional": [], "addedOpen": [],
    "alreadyRetiredByConcurrentMain": sorted(OVERLAP),
    "otherPeerRetirementsPreserved": sorted(PEER_ONLY),
    "laterPeerRetirementsPreserved": later_peer_retirements,
    "layoutAdjustments": {},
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
            "discCofinalCollars": disc_collar_binding,
            "continuationCofinalCollars": continuation_collar_binding,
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
        "The user-authorized reconciled reduction removes fifteen additional Open deductions "
        "after preserving current accepted peer progress. All surviving node positions, panels and viewport remain exact.")

# Preserve current public manuscript metadata, reference definitions and surviving node bindings.
references = json.loads(Path("blueprint/math-references.json").read_text())
prior_references = read(SOURCE, "blueprint/math-references.json")
base_references = read(BASE, "blueprint/math-references.json")
assert set(references["nodes"]) == set(before) - RETIRED
for key, value in references["nodes"].items():
    assert value == base_references["nodes"][key]
    if key in prior_references["nodes"]:
        if key in passive_promotions:
            assert without(value, {"note"}) == without(prior_references["nodes"][key], {"note"})
        else:
            assert value == prior_references["nodes"][key]
assert references["sources"] == base_references["sources"]
assert references["references"] == base_references["references"]
assert len(references["references"]) == 118
assert sum(r.get("source") == "manuscript" for r in references["references"].values()) == 88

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
summary = f"""# Fifteen additional Open obligations removed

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

Exactly **15 Open actions are retired**, with no new action or status promotion.
These are fifteen fewer unfinished actions after accounting for every retained
producer and same-data attachment. All current peer progress is preserved. The passive generic proof promotions
are recorded separately and receive no reduction credit.

The earlier published tree 6ac5648 validated fifteen retirements against 12c.
Five landed independently in PR233 before integration and receive no duplicate
credit. This contribution contains the remaining ten and five further deductions:
the canonical continuation operator, fixed-K weighted boundary cancellation,
boundary-germ class addition, finite breaking-carrier assembly and disc-value
uniqueness by the original measured absorption estimate. PR238 and PR239's independent cuts and
proofs remain intact. PR247's cofinal-collar route and all four generic/raw
actions remain active with their current peer statuses. Its archive preserves PR240's accepted local-fullness
record and hypotheses. PR195's Conditional energy-convergence result and both
original supplier hypotheses remain exact. PR261's proved generic escape theorem
and its exact sources, evidence and reference note are preserved as peer progress. PR195's Open-to-Conditional change does
not decrease unfinished work and receives no reduction credit here.
This contribution does not count any peer's retirements.

## The fifteen deductions

"""
summary += "\n".join("- " + chr(96) + key + chr(96) + ": " + reasons[key] for key in sorted(RETIRED))
summary += """

## Exact scope and selected data

Every surviving statement, assumption, selected witness, status and source list
is unchanged. Each surviving prerequisite closure is exactly its current-main
closure with the fifteen retired IDs removed. Original records and source
contracts are archived before rewiring. Every surviving conditional hypothesis,
its order and its producer pointer remain unchanged; no redirect is needed.
PR247's original archive and accepted source evidence remain exact.

The analytic sections, actual Fredholm and surjectivity constructions, relative
open native charts, correction families, physical equations, endpoint estimates,
class/index bookkeeping, energy conservation and full coverage remain explicit.
The consumer proofs still need direct theorem applications and record-assembly
terms. These are proof-route reductions through existing results and explicit
definitions; this contribution does not claim fifteen newly compiled native
construction theorems. The full Jain theorem remains Open.

One common c* is selected once for the entire original relative family inside
its preassigned ball. The countable cover uses the jointly OPEN native
neighborhood homeomorphisms; smooth residuals or zero/PDE equivalence alone
are insufficient. The actual native realization remains an Open input.
All original analytic inputs reach all 86 former selector descendants at
the review baseline, with the actual integration checked separately.

One canonical Phi_K is defined for each original selected K and shared among
all nine consumers. Its rectangular matrix uses output rows and input columns,
the full native index-zero fibres and the unchanged original weights. Native
input is the positive end; output is the negative end. No geometric choice,
subset, reindexing, gauge or chain-map identity is added.

The revised disc and fixed-K collars use the SAME raw recoveries and the
retained Open proper-ray theorem. Choose one entire gamma/theta family for each
original correction family and finite tagged carrier, and share it across its
consumers. The reciprocal is in the new ray coordinate; physical derivatives,
classes, weights and quantitative estimates remain at the old physical parameter.
The pointwise old-time selector need not be continuous. No physical-scale or
physical-neck injectivity is asserted.

The class-addition shortcut concerns boundary germs of these same collars.
Pointwise raw identities pull back along theta, and exact cofinality transfers
eventual weights and every-tail coverage. The original identity interval is
only restricted. No new homotopy or identity on arbitrary unshrunk collars is
claimed. All three generic topology actions and raw-disc full convergence retain
their complete original contracts and prerequisites. The current peer statuses
are preserved: generic escape is now proved; proper-ray and raw-disc full
convergence remain Open. The compact-path-arcs status is copied from actual main.

## Paper and external reuse

This blueprint-only integration preserves the current NEW_PAGE_COUNT-page public
manuscript, both its TeX/PDF bytes and every reference definition. A revised
manuscript has been prepared separately. Its publication awaits explicit approval
after automatic review blocked manuscript-derived disclosure. No new manuscript
content, edit script, patch, PDF or asset bundle is included here.

The already public historical manuscript reviews copied from 6ac describe that
earlier feature snapshot; they do not certify a new paper build in this integration.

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

Every surviving node position, panel and viewport is unchanged. The former
breaking-carrier-finite node is itself retired, so neither its old offset nor
its two special incoming-arrow routes is needed. The unchanged migration helper
routes the newly direct dependency arrows.

reconciled-mathematical-review.md contains the exact deductions.
reconciled-validation.json binds all graph, source, witness, conditional-premise,
geometry and current-manuscript preservation checks to the actual immutable integration base.
Earlier final-spec/final-validation reports are historical evidence for the
successful fifteen-cut publication against 12c.
"""
summary = summary.replace("NEW_PAGE_COUNT", str(PAPER_PAGES))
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
        f"The [fifteen-obligation reduction]({link}) removes **15 additional Open obligations: "
        f"{before_counts['open']} → {TARGET['open']}**, while preserving current parallel progress. "
        f"The active blueprint has **{TARGET['nodes']} actions and {TARGET['edges']} arrows: "
        f"{TARGET['proved']} Formalized, {TARGET['open']} Open and {TARGET['conditional']} Conditional**. "
        f"Total unfinished work decreases **{unfinished_before} → {unfinished_after}**. "
        "No action is added or promoted. All surviving mathematical contracts and selected "
        "witnesses are retained, including all four generic/raw actions from PR247 and their current peer statuses. "
        "The prepared manuscript revision is awaiting separate publication approval."
    )
    if name == "blueprint/README.md":
        leading += (" The [complete source audit](evidence/complete-source-audit.json) "
                    "retains the current source evidence and final-proof dependencies.")
    value = value[:start] + leading + value[end:]
    Path(name).write_text(value)
(HERE / "reconciled-prior-count-summaries.md").write_text("\n".join(prior_paragraphs).rstrip("\n") + "\n")

folder_readme = HERE / "README.md"
folder_readme.write_text(
    "# Current fifteen-obligation integration\n\n"
    f"See [reconciled-summary.md](reconciled-summary.md): **15 additional Open retirements, "
    f"{before_counts['open']} → {TARGET['open']}**, preserving every current peer contribution. "
    "The earlier fifteen-cut report is a valid historical snapshot; five of its cuts "
    "landed independently before this integration. Five further deductions are included here.\n\n"
    "## Earlier reviewed snapshots\n\n" + folder_readme.read_text()
)

# The former carrier node is itself retired; no node moves or special rerouting remain.
# Refresh migration fingerprints after attaching the reviewed references.
migration = json.loads(Path(REPORT).read_text())
for name in migration["outputSha256"]:
    migration["outputSha256"][name] = sha(Path(name).read_bytes())
migration["manuscriptPreservation"] = {
    "baseline": BASE, "paperSha256": PAPER_HASHES,
    "manuscriptPages": PAPER_PAGES,
    "currentManuscriptAndReferenceDefinitionsUnchanged": True,
    "currentPeerNodeBindingsRetained": True,
    "newManuscriptAssetsIncluded": False,
    "referenceDefinitions": 118, "preservedReadingAnchors": 88,
}
migration["explicitArrowRoutes"] = {
    "changedEdgeCount": 0,
    "reason": "The former moved carrier node is now retired; the unchanged helper handles new dependency arrows.",
    "allSurvivingNodeGeometryPreserved": True,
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
    expected_conditions = before[key].get("conditionalOn")
    assert node.get("conditionalOn") == expected_conditions, ("Conditional hypothesis changed", key)
assert after_closure[after_data["meta"]["proofRoot"]] | {after_data["meta"]["proofRoot"]} == set(after)
descendants = [k for k in after if selector in before_closure[k]]
assert set(descendants) == {k for k in reviewed if k not in RETIRED and selector in reviewed_closure[k]}
assert len(descendants) == 86
for key in descendants:
    assert set(analytic_inputs + cover_inputs) <= after_closure[key]
assert after_data["meta"]["derivedWitnessBindings"]["homotopyRelativeParameter"] == binding
assert after_data["meta"]["derivedWitnessBindings"]["canonicalContinuationOperator"] == operator_binding
assert after_data["meta"]["derivedWitnessBindings"]["discCofinalCollars"] == disc_collar_binding
assert after_data["meta"]["derivedWitnessBindings"]["continuationCofinalCollars"] == continuation_collar_binding
assert {key: after[key]["status"] for key in new_peer_actions} == peer_input_status
for key in PASSIVE_GENERIC:
    assert after[key] == before[key], ("Passive peer card changed during migration", key)
for selected_binding in (disc_collar_binding, continuation_collar_binding):
    assert not (set(selected_binding["inputs"]) & RETIRED)
for selected_binding in (disc_collar_binding, continuation_collar_binding):
    for key in selected_binding["consumers"]:
        assert set(selected_binding["inputs"]) <= after_closure[key]
        assert generic_inputs <= after_closure[key]
for key in operator_consumers:
    assert set(operator_binding["inputs"]) <= after_closure[key]

audit_name = "blueprint/" + before_data["meta"]["sourceAudit"]
old_audit, audit = read(BASE, audit_name), json.loads(Path(audit_name).read_text())
assert audit["sourceSha256"] == old_audit["sourceSha256"]
assert len(audit["sourceSha256"]) >= 3192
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
for key in PASSIVE_GENERIC:
    assert audit["activeContracts"][key] == old_audit["activeContracts"][key]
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
    if name != str(HERE / "README.md") and name not in PAPER_HASHES:
        assert Path(name).read_bytes() == raw(SOURCE, name), name
for prefix in ["JainFirst", "tools", "ci", "docs", ".github", "paper", "lean-toolchain", "lake-manifest.json", "lakefile.toml", "AGENTS.md"]:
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
assert set(shapes) == set(after)
assert all(shapes[k] == old_shapes[k] for k in after)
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
    "laterPeerRetirementsPreserved": later_peer_retirements,
    "ownNetDecreaseInUnfinishedActions": unfinished_before - unfinished_after,
    "newActions": 0, "statusPromotions": 0,
    "survivingContractsAndPrerequisiteClosuresPreserved": True,
    "allCurrentSourceFingerprintsPreserved": len(audit["sourceSha256"]),
    "peerFilesPreservedByteExactly": peer_preserved,
    "reviewedPR233Commit": PEER233,
    "allCurrentPeerEvidencePathsPreserved": peer_evidence_paths,
    "semanticReviewBaseline": REVIEWED,
    "acceptedPeerBaseline": ACCEPTED_PEER_BASE,
    "compatibleMainChanges": compatible_main_changes,
    "protectedInterfaceCount": len(footprint),
    "compatibleMainGate": (
        "Current main descends the reviewed baseline. All15 target records/ancestor sets, "
        "all reviewed ancestor/consumer/selected-witness interfaces and prerequisites, "
        "every reviewed actual source byte and regular-file mode, pins, validators, "
        "manuscript and reference definitions are frozen. The only permitted passive "
        "updates are Open-to-Proved status/files/evidence/reference-note changes for "
        "the exact unchanged generic escape and compact-path-arcs propositions; all "
        "actual peer statuses, audit records and source bytes are preserved with zero credit. No changed instruction, new "
        "consumer or unknown exact retired-ID reference is permitted. Current source "
        "tables, peer packets and all surviving prerequisite closures are preserved."
    ),
    "currentOriginalRecordsArchived": len(history["nodes"]),
    "singleCommonRelativeParameterRetained": True,
    "formerSelectorDescendantsRetainingAllInputs": len(descendants),
    "canonicalContinuationOperatorConsumers": operator_consumers,
    "canonicalContinuationOperatorBinding": operator_binding,
    "conditionalHypothesisTextsAndOrderPreserved": True,
    "noConditionalRedirectRequired": True,
    "retainedNewPeerActions": sorted(new_peer_actions),
    "retainedPeerInputStatuses": peer_input_status,
    "passivePeerPromotionsPreservedWithoutReductionCredit": passive_promotions,
    "selectedCofinalCollarFamilies": [disc_collar_binding, continuation_collar_binding],
    "layoutOffsets": spec["layoutAdjustments"],
    "otherNodesPanelsAndViewportUnchanged": True,
    "specialCarrierArrowReroutingRequired": False,
    "allSurvivingNodeGeometryUnchanged": True,
    "paperSha256": PAPER_HASHES, "referenceDefinitions": 118, "readingAnchors": 88,
    "manuscriptPages": PAPER_PAGES,
    "currentManuscriptAndReferenceDefinitionsUnchanged": True,
    "newManuscriptAssetsIncluded": False,
    "manuscriptUpdatePendingPublicationApproval": True,
    "sourceBuildAndAxiomBoundary": "No Lean source, dependency pin or production validator changed. No new Lean compilation or axiom acceptance claimed.",
    "unchangedBlueprintBuild": True,
    "proofRootStillOpen": after[after_data["meta"]["proofRoot"]]["status"] == "open",
}
assert validation["proofRootStillOpen"]
write(HERE / "reconciled-validation.json", validation)
for name in migration["outputSha256"]:
    migration["outputSha256"][name] = sha(Path(name).read_bytes())
write(REPORT, migration)

command("git", "add", "README.md", "leftover_plan.md", "blueprint")
changed = git("diff", "--cached", "--name-only", BASE).splitlines()
allowed_core = {
    "README.md", "leftover_plan.md", "blueprint/README.md", "blueprint/archived.html",
    "blueprint/atomic/catalogue.json", "blueprint/atomic/decisions.json", "blueprint/atomic/manifest.json",
    "blueprint/dependency_graph.svg", audit_name, "blueprint/frozen.json", "blueprint/frozen.lock.json",
    "blueprint/frozen_layout.json", "blueprint/index.html", "blueprint/layout_areas.json",
    "blueprint/math-references.json", "blueprint/milestones.json",
}
assert all(name in allowed_core | set(copied) | {HISTORY, REPORT}
           or name.startswith(str(HERE) + "/") for name in changed), changed
assert not any(name.startswith("paper/") for name in changed), "Manuscript publication excluded"
command("git", "diff", "--cached", "--check")
assert not git("diff", "--name-only")
assert remote("main") == BASE, "Main changed during reconciliation; hold publication for review"
assert remote(BRANCH) == SOURCE, "Feature changed during reconciliation"
tree = git("write-tree")
command("git", "config", "user.name", "github-actions[bot]")
command("git", "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
commit = git("commit-tree", tree, "-p", BASE, "-p", SOURCE,
             "-m", "proof: remove fifteen further Open obligations and preserve parallel progress")
command("git", "push", "origin", commit + ":refs/heads/" + BRANCH)
assert remote(BRANCH) == commit
receipt = {**validation, "commit": commit, "tree": tree,
           "featureBranch": BRANCH, "changedPaths": changed}
print(json.dumps(receipt, indent=2), flush=True)
summary_file = os.environ.get("GITHUB_STEP_SUMMARY")
if summary_file:
    with open(summary_file, "a") as stream:
        stream.write("# Fifteen fewer Open obligations\n\n")
        stream.write("Published commit " + commit + ", tree " + tree + ".\n\n")
        stream.write(f"Open {before_counts['open']} to {TARGET['open']}; Formalized "
                     f"{TARGET['proved']} and Conditional {TARGET['conditional']} unchanged. "
                     f"Unfinished {unfinished_before} to {unfinished_after}. "
                     "Five prior overlaps receive no duplicate credit.\n\n")
        stream.write(RUN_URL + "\n")
