#!/usr/bin/env python3
"""Transport six reviewed blueprint blobs to the contribution branch only.

This does not run Lean, decide mathematical acceptance, regenerate a layout, or
merge a PR. The payload is produced by the normal frozen builder and separately
reviewed before this transport is activated. Credentials remain in checkout's
scoped Git configuration; captured Git diagnostics are never printed.
"""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile
import xml.etree.ElementTree as ET
import zlib
from collections import Counter

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "astra-573d-paper-gap"
REF = "refs/heads/" + BRANCH
ACTION = "continuation-maps--breaking-value-uniqueness"
PREFIX = "docs/validation/continuation-breaking-value-uniqueness-573d/"
PACKET = PREFIX + "hosted-48456081570/"
PAYLOAD = PREFIX + "publication-reconcile-6065/"
REVIEW = PAYLOAD + "candidate-review.json"
BUILD = PAYLOAD + "blueprint-build-receipt.json"
HELPER = "tools/lean/continuation_value_metadata_reconcile6065_573d.py"
WORKFLOW = ".github/workflows/continuation-value-metadata-reconcile6065-573d.yml"
REPORT = PACKET + "independent-verification-report.json"
CONTRACT = PACKET + "original-contract-acceptance.json"
REPORT_SHA = "c2868cc8e1a68d9d014940d09cd9a7bb632b84b4a237676b9b2fa01803472b3e"
CONTRACT_SHA = "c150a7b9e2747320f3d583e6482e74711329b59b14be8353a766781a7e3adb3f"
PROOF_HEAD = "fb50f55a85b2e6f4a461f217dbe16df5e664679b"
TESTED = "28ee962b4a0c28c12904d72dd20276d4ec85a9a6"
TARGETS = (
    "blueprint/atomic/catalogue.json", "blueprint/coordination.md",
    "blueprint/dependency_graph.svg", "blueprint/evidence/complete-source-audit.json",
    "blueprint/index.html", "blueprint/milestones.json",
)
NEEDS = [
    "continuation-maps--breaking-coherent-corrections",
    "continuation-maps--breaking-nonlinear-remainder",
    "continuation-maps--breaking-uniform-frames",
    "continuation-maps--breaking-phase-slice",
    "continuation-maps--breaking-equation-continuity",
]
CONDITIONS = [NEEDS[0], NEEDS[3], NEEDS[4]]
MAX_PART = 262144
MAX_ARCHIVE = 16 * 1024**2
MAX_TAR = 64 * 1024**2


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def git(*args):
    p = subprocess.run(["git", *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    need(p.returncode == 0, "Git operation failed: " + args[0])
    return p.stdout


def textgit(*args):
    return git(*args).decode().strip()


def tree(revision):
    result = {}
    for raw in git("ls-tree", "-rz", "--full-tree", revision).split(b"\0"):
        if raw:
            header, path = raw.split(b"\t", 1)
            result[path.decode()] = tuple(header.decode().split())
    return result


def checked(repo, snapshot, path):
    need(snapshot.get(path, ())[:2] in {("100644", "blob"), ("100755", "blob")}, "Nonregular tracked file: " + path)
    p = repo / path
    need(p.is_file() and not p.is_symlink(), "Missing or linked checked file: " + path)
    raw = p.read_bytes()
    need(blob(raw) == snapshot[path][2], "Checkout differs from Git: " + path)
    return raw


def load_payload(repo, snapshot, manifest_sha):
    raw = checked(repo, snapshot, PAYLOAD + "manifest.json")
    need(sha(raw) == manifest_sha, "Reviewed manifest differs")
    m = json.loads(raw)
    need(m["schema"] == "continuation-value-reviewed-metadata-transport-573d/v1"
         and m["repository"] == REPOSITORY and m["branch"] == BRANCH
         and m["action"] == ACTION and m["proof_head"] == PROOF_HEAD
         and m["tested_integration"] == TESTED and set(m["files"]) == set(TARGETS),
         "Transport scope differs")
    need(re.fullmatch(r"[0-9a-f]{40}", m["seed_commit"])
         and re.fullmatch(r"[0-9a-f]{40}", m["metadata_base_commit"]), "Invalid reviewed ancestors")
    need(0 < m["archive_bytes"] <= MAX_ARCHIVE and 0 < m["tar_bytes"] <= MAX_TAR
         and 0 < len(m["parts"]) <= MAX_ARCHIVE // MAX_PART, "Invalid payload bounds")
    parts = []
    for i, row in enumerate(m["parts"]):
        need(row["path"] == PAYLOAD + f"payload.tar.gz.part-{i:04d}", "Wrong part sequence")
        body = checked(repo, snapshot, row["path"])
        need(0 < len(body) == row["bytes"] <= MAX_PART and sha(body) == row["sha256"]
             and blob(body) == row["git_blob"], "Payload part differs")
        if i + 1 < len(m["parts"]):
            need(len(body) == MAX_PART, "Nonfinal part is not the fixed transfer size")
        parts.append(body)
    archive = b"".join(parts)
    need(len(archive) == m["archive_bytes"] and sha(archive) == m["archive_sha256"],
         "Complete compressed payload differs")
    decoder = zlib.decompressobj(16 + zlib.MAX_WBITS)
    raw_tar = decoder.decompress(archive, m["tar_bytes"] + 1)
    need(len(raw_tar) == m["tar_bytes"] and decoder.eof and not decoder.unused_data
         and not decoder.unconsumed_tail and sha(raw_tar) == m["tar_sha256"],
         "Unexpected gzip expansion, trailing stream or tar identity")
    bodies = {}
    with tarfile.open(fileobj=io.BytesIO(raw_tar), mode="r:") as source:
        for member in source:
            need(member.name in TARGETS and member.name not in bodies
                 and member.type == tarfile.REGTYPE and member.mode == 0o644
                 and member.uid == member.gid == member.mtime == 0
                 and not member.pax_headers and not member.linkname,
                 "Archive member is outside the six canonical regular files")
            row = m["files"][member.name]
            need(member.size == row["bytes"], "Member size differs")
            body = source.extractfile(member).read()
            need(len(body) == row["bytes"] and sha(body) == row["sha256"]
                 and blob(body) == row["git_blob"], "Reviewed output differs")
            bodies[member.name] = body
    need(set(bodies) == set(TARGETS), "Missing reviewed output")
    return m, bodies


def validate_contract(repo, snapshot, bodies):
    report_raw = checked(repo, snapshot, REPORT)
    contract_raw = checked(repo, snapshot, CONTRACT)
    need(sha(report_raw) == REPORT_SHA and sha(contract_raw) == CONTRACT_SHA,
         "Accepted evidence or original-contract record changed")
    report, contract = json.loads(report_raw), json.loads(contract_raw)
    need(report["status"] == "accepted-compiler-and-actual-audit-evidence"
         and contract["status"] == "accepted-original-contract-conditional-application"
         and report["provider"] == contract["provider"]
         and report["provider"]["integration_source_commit"] == TESTED
         and report["provider"]["branch_head"] == PROOF_HEAD,
         "Accepted evidence source binding differs")
    pins = report["reviewed_source_control_sha256"]
    need(len(pins) == 15 and pins == contract["reviewed_source_control_sha256"],
         "Accepted source/control inventory differs")
    for path, digest in pins.items():
        need(sha(checked(repo, snapshot, path)) == digest, "Accepted source/control changed: " + path)
    for path in ("blueprint/milestones.json", "blueprint/atomic/catalogue.json"):
        old, new = json.loads(checked(repo, snapshot, path)), json.loads(bodies[path])
        need(list(old) == list(new), "Metadata container fields differ")
        for key in old:
            if key != "nodes":
                need(old[key] == new[key], "Peer metadata container changed")
        need(len(old["nodes"]) == len(new["nodes"]), "Action count changed")
        changed = []
        for a, b in zip(old["nodes"], new["nodes"]):
            need(a["id"] == b["id"], "Action inventory/order changed")
            if a != b:
                changed.append(a["id"])
                need(a["id"] == ACTION and a["status"] == "open" and b["status"] == "conditional",
                     "Status update is outside the original action")
                allowed = {"status", "conditionalOn", "files", "evidence"}
                need({k: v for k, v in a.items() if k not in allowed}
                     == {k: v for k, v in b.items() if k not in allowed}, "Original action changed")
                need(a["needs"] == b["needs"] == NEEDS
                     and [c["node"] for c in b["conditionalOn"]] == CONDITIONS,
                     "Original prerequisites or unfinished realizations differ")
                for key in ("id", "title", "statement", "assumptions", "needs"):
                    need(a[key] == contract["original_contract"][key], "Original contract mismatch")
        need(changed == [ACTION], "Expected exactly the one target status update")


def validate_preservation(repo, snapshot, bodies):
    old_audit = json.loads(checked(repo, snapshot, "blueprint/evidence/complete-source-audit.json"))
    audit = json.loads(bodies["blueprint/evidence/complete-source-audit.json"])
    mutable = {"activeContracts", "sourceSha256", "statusCounts"}
    need(set(old_audit) <= set(audit) and len(set(audit) - set(old_audit)) == 1,
         "Source-audit sections were removed or unrelated sections added")
    for key in set(old_audit) - mutable:
        need(old_audit[key] == audit[key], "Peer source-audit section changed: " + key)
    own = audit[next(iter(set(audit) - set(old_audit)))]
    need(own.get("action") == ACTION or own.get("actions") == [ACTION], "New audit section has another scope")
    need(set(old_audit["activeContracts"]) == set(audit["activeContracts"]), "Audit action inventory changed")
    for node, row in old_audit["activeContracts"].items():
        if node != ACTION:
            need(audit["activeContracts"][node] == row, "Peer action source contract changed")
    for path, digest in old_audit["sourceSha256"].items():
        need(audit["sourceSha256"].get(path) == digest, "Previous source fingerprint changed")
    for path in set(audit["sourceSha256"]) - set(old_audit["sourceSha256"]):
        need(path.startswith((PREFIX, "JainFirst/Unconditional/ContinuationBreakingValueUniqueness/"))
             and sha(checked(repo, snapshot, path)) == audit["sourceSha256"][path],
             "Unrelated or unbound additional source fingerprint")
    old_nodes = json.loads(checked(repo, snapshot, "blueprint/milestones.json"))["nodes"]
    nodes = json.loads(bodies["blueprint/milestones.json"])["nodes"]
    counts = Counter(node["status"] for node in nodes)
    old_counts = Counter(node["status"] for node in old_nodes)
    need(audit["statusCounts"] == dict(counts) and old_audit["statusCounts"] == dict(old_counts)
         and counts["open"] == old_counts["open"] - 1
         and counts["conditional"] == old_counts["conditional"] + 1
         and counts["proved"] == old_counts["proved"], "Status count delta differs")
    node = next(n for n in nodes if n["id"] == ACTION)
    need(audit["activeContracts"][ACTION]["nodeSha256"]
         == sha(json.dumps(node, ensure_ascii=False, sort_keys=True).encode()), "Target review does not bind its node")
    coord, owned_counts = [], []
    for raw in (checked(repo, snapshot, "blueprint/coordination.md"), bodies["blueprint/coordination.md"]):
        lines = raw.decode().splitlines(keepends=True)
        owned = [line for line in lines if ACTION in line and "573d" in line and BRANCH in line]
        owned_counts.append(len(owned))
        coord.append([line for line in lines if line not in owned])
    need(tuple(owned_counts) in {(0, 1), (1, 1)}, "Expected zero/one old and exactly one new owned coordination line")
    need(coord[0] == coord[1], "Peer coordination text changed")
    svg = []
    for raw in (checked(repo, snapshot, "blueprint/dependency_graph.svg"), bodies["blueprint/dependency_graph.svg"]):
        root = ET.fromstring(raw)
        found = [g for g in root.iter("{http://www.w3.org/2000/svg}g")
                 if g.get("class") == "node" and g.findtext("{http://www.w3.org/2000/svg}title") == ACTION]
        need(len(found) == 1, "Expected one target SVG node")
        for child in found[0].iter():
            if child.tag.rsplit("}", 1)[-1] in {"ellipse", "polygon", "path"}:
                for key in ("fill", "stroke", "stroke-width"):
                    child.attrib.pop(key, None)
            if child.tag == "{http://www.w3.org/2000/svg}a":
                child.attrib.pop("{http://www.w3.org/1999/xlink}title", None)
        svg.append(ET.tostring(root))
    need(svg[0] == svg[1], "SVG geometry, arrows or peer node rendering changed")
    html = []
    for raw, graph, expected_nodes in (
        (checked(repo, snapshot, "blueprint/index.html"), checked(repo, snapshot, "blueprint/dependency_graph.svg"), old_nodes),
        (bodies["blueprint/index.html"], bodies["blueprint/dependency_graph.svg"], nodes),
    ):
        text = raw.decode()
        need(text.count("const data = ") == 1 and text.count("<svg") == text.count("</svg>") == 1,
             "Unexpected generated HTML structure")
        start = text.index("const data = ") + len("const data = ")
        data, length = json.JSONDecoder().raw_decode(text[start:])
        generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
        need([{k: v for k, v in n.items() if k not in generated} for n in data["nodes"]] == expected_nodes,
             "HTML nodes differ from the reviewed milestones")
        data["nodes"] = [n for n in data["nodes"] if n["id"] != ACTION]
        data["meta"].pop("generated", None)
        data["meta"].pop("source_digest", None)
        outside = text[:start] + "REVIEWED_DATA" + text[start + length:]
        left, right = outside.index("<svg"), outside.index("</svg>") + len("</svg>")
        need(ET.tostring(ET.fromstring(outside[left:right])) == ET.tostring(ET.fromstring(graph)),
             "Embedded SVG differs from the reviewed standalone graph")
        outside = outside[:left] + "REVIEWED_SVG" + outside[right:]
        expected_counts = Counter(n["status"] for n in expected_nodes)
        for status, label in (("proved", "Formalized"), ("open", "Open"), ("conditional", "Conditional")):
            marker = f'<i class="key {status}"></i>{label} ({expected_counts[status]})'
            need(outside.count(marker) == 1, "Status legend does not display the exact action count")
            outside = outside.replace(marker, f"REVIEWED_{status.upper()}_COUNT")
        html.append((data, outside))
    need(html[0] == html[1], "Peer HTML data, header, styles or scripts changed")


def main():
    repo = Path.cwd().resolve()
    need(os.environ.get("GITHUB_ACTIONS") == "true" and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and os.environ.get("GITHUB_REF") == REF,
         "Wrong hosted publication context")
    head = os.environ.get("GITHUB_SHA", "")
    need(re.fullmatch(r"[0-9a-f]{40}", head) and textgit("rev-parse", "HEAD") == head
         and os.environ.get("GITHUB_WORKFLOW_SHA") == head
         and os.environ.get("GITHUB_WORKFLOW_REF") == REPOSITORY + "/" + WORKFLOW + "@" + REF,
         "Checkout and executing workflow differ from the exact event head")
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    need(event["repository"]["full_name"] == REPOSITORY and event["ref"] == REF
         and event["after"] == head and not event.get("deleted"), "Push event binding differs")
    need(Path(__file__).resolve() == repo / HELPER, "Unexpected helper location")
    manifest_sha, helper_sha = (os.environ.get(k, "") for k in
                                ("TRANSPORT_MANIFEST_SHA256", "TRANSPORT_HELPER_SHA256"))
    need(all(re.fullmatch(r"[0-9a-f]{64}", v) for v in (manifest_sha, helper_sha)), "Missing immutable transport pins")
    need(not git("status", "--porcelain", "-z", "--untracked-files=all"), "Unclean publication checkout")
    allowed_remote = ("https://github.com/" + REPOSITORY, "https://github.com/" + REPOSITORY + ".git")
    need(textgit("remote", "get-url", "origin") in allowed_remote
         and textgit("remote", "get-url", "--push", "origin") in allowed_remote, "Unexpected Git remote")
    snapshot = tree(head)
    need(sha(checked(repo, snapshot, HELPER)) == helper_sha, "Reviewed helper differs")
    checked(repo, snapshot, WORKFLOW)
    manifest, bodies = load_payload(repo, snapshot, manifest_sha)
    seed = manifest["seed_commit"]
    need(manifest["helper_sha256"] == helper_sha
         and event["before"] == seed
         and textgit("rev-list", "--parents", "-n", "1", head).split() == [head, seed],
         "Activation must have exactly the reviewed source/evidence seed parent")
    for ancestor in (manifest["metadata_base_commit"], PROOF_HEAD, TESTED):
        git("merge-base", "--is-ancestor", ancestor, seed)
    original = tree(seed)
    allowed_additions = {HELPER, WORKFLOW, PAYLOAD + "manifest.json", REVIEW, BUILD} | {p["path"] for p in manifest["parts"]}
    changed = {p for p in set(original) | set(snapshot) if original.get(p) != snapshot.get(p)}
    need(changed == allowed_additions and all(p not in original and snapshot[p][:2] == ("100644", "blob") for p in changed),
         "Activation must add exactly the reviewed helper, workflow, manifest and payload parts")
    for path in TARGETS:
        need(snapshot[path] == original[path] == ("100644", "blob", manifest["files"][path]["input_git_blob"]),
             "Reviewed destination baseline differs: " + path)
        before = checked(repo, snapshot, path)
        need(len(before) == manifest["files"][path]["input_bytes"]
             and sha(before) == manifest["files"][path]["input_sha256"], "Input content identity differs")
    for key, path in (("independent_final_review", REVIEW), ("normal_blueprint_build", BUILD)):
        row = manifest[key]
        record = checked(repo, snapshot, path)
        need(row["path"] == path and sha(record) == row["sha256"] and blob(record) == row["git_blob"]
             and len(record) == row["bytes"], "Reviewed candidate or actual build receipt changed")
    for path, digest in manifest["preserved_sha256"].items():
        need(path not in TARGETS and sha(checked(repo, snapshot, path)) == digest, "Preserved input differs: " + path)
    validate_contract(repo, snapshot, bodies)
    validate_preservation(repo, snapshot, bodies)
    need(textgit("ls-remote", "--exit-code", "--refs", "origin", REF).split() == [head, REF],
         "Owned branch advanced before publication")
    for path, raw in bodies.items():
        destination = repo / path
        need(not any(p.is_symlink() for p in (destination, *destination.parents)), "Linked destination")
        destination.write_bytes(raw)
    git("add", "--force", "--", *TARGETS)
    proposed = textgit("write-tree")
    after = tree(proposed)
    need({p for p in set(snapshot) | set(after) if snapshot.get(p) != after.get(p)} == set(TARGETS)
         and all(after[p] == ("100644", "blob", manifest["files"][p]["git_blob"]) for p in TARGETS)
         and not git("diff", "--name-only"), "Proposed tree differs from the six exact reviewed outputs")
    receipt_path = Path(os.environ["RUNNER_TEMP"]) / "continuation-value-reconciliation6065-573d.json"
    receipt = {"schema": "continuation-value-metadata-publication-573d/v1", "result": "prepared-exact-reviewed-transport",
               "repository": REPOSITORY, "branch": BRANCH, "activation_head": head, "source_seed": seed,
               "metadata_base": manifest["metadata_base_commit"], "proof_head": PROOF_HEAD, "tested_integration": TESTED,
               "tree": proposed, "manifest_sha256": manifest_sha, "helper_sha256": helper_sha,
               "workflow_sha256": sha(checked(repo, snapshot, WORKFLOW)),
               "workflow_git_blob": snapshot[WORKFLOW][2], "run_id": os.environ["GITHUB_RUN_ID"],
               "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
               "accepted_report_sha256": REPORT_SHA, "original_contract_sha256": CONTRACT_SHA,
               "source_control_sha256": json.loads(checked(repo, snapshot, REPORT))["reviewed_source_control_sha256"],
               "independent_final_review": manifest["independent_final_review"],
               "normal_blueprint_build": manifest["normal_blueprint_build"],
               "preserved_sha256": manifest["preserved_sha256"], "parts": manifest["parts"],
               "archive_sha256": manifest["archive_sha256"], "archive_bytes": manifest["archive_bytes"],
               "tar_sha256": manifest["tar_sha256"], "tar_bytes": manifest["tar_bytes"],
               "files": manifest["files"], "transport_only": True, "mathematical_acceptance_changed": False,
               "publication_paths": sorted(TARGETS), "exact_event_head_fast_forward_lease": True}
    with tempfile.TemporaryDirectory(prefix="continuation-value-publish-573d-") as directory:
        hooks = Path(directory)
        git("-c", "core.hooksPath=" + directory, "-c", "user.name=github-actions[bot]",
            "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
            "commit", "--quiet", "--no-gpg-sign", "-m", "Reconcile accepted continuation value uniqueness metadata on 6065 (573d)")
        published = textgit("rev-parse", "HEAD")
        need(textgit("rev-list", "--parents", "-n", "1", published).split() == [published, head]
             and textgit("rev-parse", published + "^{tree}") == proposed, "Unexpected publication commit")
        receipt["commit"] = published
        receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
        hook = hooks / "pre-push"
        hook.write_text("#!/usr/bin/env python3\nimport sys\nrows=[s.split() for s in sys.stdin if s.strip()]\n"
                        f"ok=(len(rows)==1 and len(rows[0])==4 and rows[0][1]=={published!r}"
                        f" and rows[0][2]=={REF!r} and rows[0][3]=={head!r})\nsys.exit(0 if ok else 1)\n")
        hook.chmod(0o755)
        git("-c", "core.hooksPath=" + directory, "-c", "push.followTags=false", "-c", "remote.origin.mirror=false",
            "push", "--porcelain", "--no-follow-tags", "origin", published + ":" + REF)
    need(textgit("ls-remote", "--exit-code", "--refs", "origin", REF).split() == [published, REF],
         "Remote branch does not read back as the published commit")
    receipt["result"] = "published-exact-reviewed-metadata"
    receipt["all_other_tree_entries_preserved"] = True
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({k: receipt[k] for k in ("result", "commit", "tree", "branch", "activation_head", "manifest_sha256")}))


if __name__ == "__main__":
    main()
