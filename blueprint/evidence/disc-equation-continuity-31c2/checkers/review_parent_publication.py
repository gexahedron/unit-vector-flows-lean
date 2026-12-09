#!/usr/bin/env python3
"""Read-only independent replay of the exact PR119 metadata publication review.

This verifies the fixed, already prepared publication commit. It never writes
the parent checkout or runs Lean. The original compiler/provenance acceptance
is separately documented; its canonical packet is rehashed here unchanged.
"""
from collections import Counter
import hashlib
import io
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tarfile
from unittest.mock import patch
import xml.etree.ElementTree as ET
import zipfile

REPO = Path("/home/agent/jain-31c-frames-acceptance")
REPORT = Path(__file__).resolve().parents[1] / "prerequisite-119-publication-review.json"
HEAD = "92e1fd5cabe61616f38ab790bbb5f774cc8f92d4"
BASE = "c920366c05d0904ac995f808b89d850b30dac08b"
SOURCE = "7c5437510c8e23d97f8fcff31157587dfa9e7c5c"
INTEGRATION = "8d7c92793c2cdb32e3654ae0fea3f22507e66087"
ACTION = "face-pregluing--disc-scale-continuous-frames"
EQUATION = "face-pregluing--disc-equation-continuity"
DIRECTORY = "blueprint/evidence/disc-scale-frames-accepted-31c2/"
PACKET = REPO / DIRECTORY
ZIP_SHA = "03c42fa37297002de978f1d30be3535d80ce50c8d8f7b02d3097b2a6191600fc"
ARCHIVE_SHA = "0c677b577625001b4f0b8d2872e2d6e290f51a377aab77ce3c6fa361b3c1ed9b"
MANIFEST_SHA = "513c27085e385caa9fa76fef35bc0a31402ae1df7e02419903b20a867ac75dcb"
JOB_SHA = "0bd73c1e1180232358c3015e20e08d9a2dd35bf739b14ff87113b40528191a81"


def sha(b): return hashlib.sha256(b).hexdigest()


def git(*args):
    return subprocess.check_output(["git", "-c", "core.pager=cat", *args], cwd=REPO)


def committed(revision, name): return git("show", revision + ":" + name)


def data(name, revision=HEAD): return json.loads(committed(revision, name))


def changed_keys(a, b): return {k for k in set(a) | set(b) if a.get(k) != b.get(k)}


def canonical(value): return json.dumps(value, sort_keys=True).encode()


def main():
    assert git("rev-parse", "HEAD").decode().strip() == HEAD
    before_status = git("status", "--porcelain")
    assert not before_status, "Parent metadata checkout must be unchanged and clean"
    changes = git("diff", "--name-only", BASE, HEAD, "--").decode().splitlines()
    permitted = {"blueprint/milestones.json", "blueprint/atomic/catalogue.json",
                 "blueprint/evidence/complete-source-audit.json", "blueprint/index.html",
                 "blueprint/dependency_graph.svg"}
    assert len(changes) == 29 and all(p in permitted or p.startswith(DIRECTORY) for p in changes)
    p = data(DIRECTORY + "publication-checks.json")
    a = data(DIRECTORY + "acceptance.json")
    assert sorted(p["trackedChangedPaths"]) == changes
    assert a["proofSourceHead"] == SOURCE and a["originalCIIntegration"] == INTEGRATION
    assert a["publicationBaseAndSubsequentMerge"] == BASE and a["newLeanRunClaimed"] is False
    assert (a["runId"], a["runAttempt"], a["jobId"], a["artifactId"]) == (48146402132, 1, 147761454531, 16209155971)
    old, new = data("blueprint/milestones.json", BASE), data("blueprint/milestones.json")
    assert old["meta"] == new["meta"]
    old_nodes, new_nodes = [{n["id"]: n for n in x["nodes"]} for x in (old, new)]
    assert len(old_nodes) == len(new_nodes) == len(old["nodes"]) == len(new["nodes"]) == 791
    assert changed_keys(old_nodes, new_nodes) == {ACTION}
    assert changed_keys(old_nodes[ACTION], new_nodes[ACTION]) == {"status", "files", "evidence"}
    assert (old_nodes[ACTION]["status"], new_nodes[ACTION]["status"]) == ("open", "proved")
    assert old_nodes[EQUATION] == new_nodes[EQUATION] and new_nodes[EQUATION]["status"] == "open"
    assert sum(len(n["needs"]) for n in new_nodes.values()) == 2332
    original = data(DIRECTORY + "original-action.json")
    assert original == old_nodes[ACTION]
    assert next(n for n in data("blueprint/milestones.json", SOURCE)["nodes"] if n["id"] == ACTION) == original
    assert a["originalActionSha256"] == sha(canonical(original))
    assert a["publishedActionSha256"] == sha(canonical(new_nodes[ACTION]))
    catalogue_old, catalogue = [data("blueprint/atomic/catalogue.json", r) for r in (BASE, HEAD)]
    assert changed_keys(catalogue_old, catalogue) == {"nodes", "sourceEvidence"}
    catalogue_old_nodes, catalogue_nodes = [{n["id"]: n for n in x["nodes"]} for x in (catalogue_old, catalogue)]
    assert len(catalogue_old_nodes) == len(catalogue_old["nodes"]) == len(catalogue_nodes) == len(catalogue["nodes"]) == 1293
    assert changed_keys(catalogue_old_nodes, catalogue_nodes) == {ACTION}
    assert all(catalogue_nodes[key] == node for key, node in new_nodes.items())
    assert changed_keys(catalogue_old["sourceEvidence"], catalogue["sourceEvidence"]) == {"discScaleFramesAccepted31c2"}
    audit_old, audit = [data("blueprint/evidence/complete-source-audit.json", r) for r in (BASE, HEAD)]
    assert changed_keys(audit_old, audit) == {"sourceSha256", "statusCounts", "activeContracts", "discScaleFramesAccepted31c2"}
    assert changed_keys(audit_old["activeContracts"], audit["activeContracts"]) == {ACTION}
    assert changed_keys(audit_old["sourceSha256"], audit["sourceSha256"]) == set(a["proofSourceFiles"])
    assert audit["discScaleFramesAccepted31c2"]["acceptanceSha256"] == sha(committed(HEAD, DIRECTORY + "acceptance.json"))
    assert Counter(n["status"] for n in old_nodes.values()) == a["statusCountsBefore"] == {"proved": 598, "open": 189, "conditional": 4}
    assert Counter(n["status"] for n in new_nodes.values()) == a["statusCountsAfter"] == audit["statusCounts"] == {"proved": 599, "open": 188, "conditional": 4}
    for name, digest in p["lockedFilesHeaderClaimsAndReferences"].items():
        assert sha(committed(BASE, name)) == sha(committed(HEAD, name)) == digest
    tracked_packet = git("ls-tree", "-r", "--name-only", HEAD, "--", DIRECTORY).decode().splitlines()
    assert set(tracked_packet) == {DIRECTORY + n for n in p["packetFileHashes"]} | {DIRECTORY + "publication-checks.json"}
    for name, digest in p["packetFileHashes"].items():
        assert sha(committed(HEAD, DIRECTORY + name)) == digest
    for name, item in a["immutableEvidenceInventory"].items():
        body = committed(HEAD, DIRECTORY + name)
        assert item == {"sha256": sha(body), "bytes": len(body)}
    original_zip = committed(HEAD, DIRECTORY + a["canonicalArtifact"])
    assert len(original_zip) == 6455072 and sha(original_zip) == a["canonicalArtifactSha256"] == ZIP_SHA
    assert hashlib.sha1(f"blob {len(original_zip)}\0".encode() + original_zip).hexdigest() == "aa93ee791fe4533e26eea7f233883a479fdce468"
    with zipfile.ZipFile(io.BytesIO(original_zip)) as z:
        assert sorted(z.namelist()) == ["evidence.sha256", "evidence.tar.gz", "manifest.json"]
        archive, manifest_bytes, checksum = [z.read(n) for n in ("evidence.tar.gz", "manifest.json", "evidence.sha256")]
    assert sha(archive) == a["innerArchiveSha256"] == ARCHIVE_SHA
    assert sha(manifest_bytes) == a["originalManifestSha256"] == MANIFEST_SHA
    assert checksum == (ARCHIVE_SHA + "  evidence.tar.gz\n").encode()
    assert committed(HEAD, DIRECTORY + "manifest.json") == manifest_bytes
    assert committed(HEAD, DIRECTORY + "evidence.sha256") == checksum
    manifest = json.loads(manifest_bytes); selected = {}
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as tar:
        members = tar.getmembers()
        assert len(members) == 143 and len({m.name for m in members}) == 143
        assert {m.name for m in members} == set(manifest["files"]) | {"manifest.json"}
        for m in members:
            assert m.isfile() and not m.issym() and not m.islnk() and not m.sparse
            assert not m.name.startswith("/") and ".." not in Path(m.name).parts
            body = tar.extractfile(m).read()
            if m.name == "manifest.json":
                assert body == manifest_bytes
            else:
                assert manifest["files"][m.name] == {"sha256": sha(body), "bytes": len(body)}
            if not m.name.startswith("run/strict/"):
                selected[m.name] = body
    preservation = data(DIRECTORY + "merged-source-preservation.json")
    sources = {n.removeprefix("source/"): b for n, b in selected.items() if n.startswith("source/")}
    assert len(sources) == 24 and set(sources) == set(preservation["sourceFiles"])
    for name, body in sources.items():
        assert preservation["sourceFiles"][name] == sha(body)
        for revision in (SOURCE, BASE, HEAD):
            assert committed(revision, name) == body
    for suffix in ("plan.json", "summary.json", "strict-results.json"):
        assert committed(HEAD, DIRECTORY + "compiler/" + suffix) == selected["run/" + suffix]
    assert committed(HEAD, DIRECTORY + "compiler/Audit.log") == selected["run/logs/JainFirst.Unconditional.DiscScaleFrames.Audit.log"]
    assert sha(committed(HEAD, DIRECTORY + a["officialJobLog"])) == JOB_SHA == a["officialJobLogSha256"]
    assert manifest["source_commit"] == INTEGRATION and manifest["owned_roots"] == a["freshOwnedRoots"]
    assert len(manifest["owned_roots"]) == 16 and len([n for n in manifest["files"] if n.startswith("run/strict/")]) == 96
    for name in ("originalFullContract", "finalSourceIncrementAndRawPacket", "completedIndependentProvenanceAndOriginReview", "machineReadableProvenanceReview"):
        assert a["independentReviews"][name] in p["packetFileHashes"]
    svg_old, svg = [ET.fromstring(committed(r, "blueprint/dependency_graph.svg")) for r in (BASE, HEAD)]
    xml_changes = []
    allowed_attrs = {"fill", "stroke", "stroke-width", "data-inputs-formalized", "{http://www.w3.org/1999/xlink}title"}

    def compare_elements(left, right, owner=None):
        assert left.tag == right.tag and left.text == right.text and left.tail == right.tail
        assert len(left) == len(right)
        if left.attrib.get("class") == "node":
            owner = left.attrib["id"].removeprefix("node-")
        for k in set(left.attrib) | set(right.attrib):
            if left.get(k) != right.get(k):
                assert owner in {ACTION, EQUATION} and k in allowed_attrs
                xml_changes.append({"node": owner, "attribute": k, "before": left.get(k), "after": right.get(k)})
        for lchild, rchild in zip(left, right): compare_elements(lchild, rchild, owner)

    compare_elements(svg_old, svg)
    assert {x["node"] for x in xml_changes} == {ACTION, EQUATION}
    headers = [re.search(rb"<header>.*?</header>", committed(r, "blueprint/index.html"), re.S).group() for r in (BASE, HEAD)]
    normalize_header = lambda h: re.sub(rb"(Formalized|Open|Conditional|Open with formalized inputs) \([0-9]+\)", rb"\1 (#)", h)
    assert normalize_header(headers[0]) == normalize_header(headers[1])
    assert committed(BASE, "blueprint/build.py") == committed(HEAD, "blueprint/build.py")
    writes = []

    def compare_write(path, text, *args, **kwargs):
        path = path.resolve()
        assert path.is_relative_to(REPO) and path.is_file()
        existing = path.read_text()
        normalize_generated = lambda s: re.sub(r'("generated": ")[^"\n]+(")', r'\1<generation-time>\2', s)
        if path == REPO / "blueprint/index.html":
            assert normalize_generated(text) == normalize_generated(existing)
        else:
            assert text == existing
        writes.append(str(path.relative_to(REPO)))
        return len(text)

    saved_argv = sys.argv
    sys.argv = [str(REPO / "blueprint/build.py")]
    try:
        with patch.object(Path, "write_text", compare_write):
            runpy.run_path(str(REPO / "blueprint/build.py"), run_name="__main__")
    finally:
        sys.argv = saved_argv
    assert set(writes) == {"blueprint/index.html", "blueprint/dependency_graph.svg", "blueprint/archived.html", "blueprint/bundled.html"}
    assert git("status", "--porcelain") == before_status
    report = {"schema": "independent-disc-scale-frames-publication-review-31c2/v1", "acceptedForPublication": True,
              "reviewer": "/root/rank_gaps", "publicationCommit": HEAD, "base": BASE,
              "proofSource": SOURCE, "originalExecutedIntegration": INTEGRATION,
              "checkerSha256": sha(Path(__file__).read_bytes()), "changedPaths": changes,
              "changedAction": ACTION, "changedFields": ["evidence", "files", "status"],
              "equationActionUnchangedAndOpen": True, "originalContractAndHypothesesUnchanged": True,
              "actions": 791, "arrows": 2332, "trackedPacketFiles": len(tracked_packet),
              "canonicalZipSha256": ZIP_SHA, "originalArchiveSha256": ARCHIVE_SHA,
              "originalManifestSha256": MANIFEST_SHA, "originalJobLogSha256": JOB_SHA,
              "sourceControlConfigurationFilesPreserved": len(sources), "inventoryMembersRehashed": 142,
              "svgOnlyStatusAndReadinessChanges": xml_changes, "headerOnlyCountChanges": True,
              "builderReplay": {"unchangedSource": True, "arguments": [], "noFreezeOrRelayout": True,
                                "writeInterceptionOnly": True, "parentFilesWritten": 0,
                                "reproducedOutputs": writes, "comparisonIgnoresOnlyGeneratedTimestamp": True},
              "parentCheckoutUnchanged": True, "newLeanExecutionClaimed": False,
              "limitations": ["Acceptance applies to the exact reviewed metadata commit and base; a rebased publication needs a new scoped delta/geometry/source-preservation check.",
                              "The original compiler and mathematical acceptance is supplied by the prior independent reviews, whose exact canonical evidence bytes are preserved here."]}
    REPORT.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"acceptedForPublication": True, "report": str(REPORT), "packetFiles": len(tracked_packet)}))


if __name__ == "__main__":
    main()
