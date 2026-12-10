"""Reconstruct one reviewed tree, validate it, and fast-forward its feature branch."""

import datetime
import hashlib
import json
import lzma
import os
from pathlib import Path
import subprocess
import tempfile
from collections import Counter


def git(*args, capture=True):
    return subprocess.check_output(["git", *args], text=True).strip() if capture else subprocess.run(["git", *args], check=True)


def verify_timestamp_only_rebuild(reviewed, rebuilt):
    """Check exact HTML equality except the builder's UTC generation timestamp.

    Both embedded JSON values must have the builder's exact serialization. We
    then change only data.meta.generated in the rebuilt value and demand full
    byte-equivalent HTML, including the SVG, script, and every other JSON field.
    """
    marker = "const data = "
    decoder = json.JSONDecoder()

    def payload(value):
        text = value.decode("utf-8")
        assert text.count(marker) == 1, "Ambiguous blueprint data binding"
        start = text.index(marker) + len(marker)
        data, end = decoder.raw_decode(text, start)
        serialized = json.dumps(data, ensure_ascii=False).replace("<", "\\u003c")
        assert text[start:end] == serialized, "Unexpected blueprint JSON encoding"
        timestamp = data["meta"]["generated"]
        assert isinstance(timestamp, str)
        assert datetime.datetime.fromisoformat(timestamp).utcoffset() == datetime.timedelta(0)
        return text, start, end, data, timestamp

    old_text, _, _, old_data, old_stamp = payload(reviewed)
    new_text, start, end, new_data, new_stamp = payload(rebuilt)
    new_data["meta"]["generated"] = old_data["meta"]["generated"]
    normalized = (new_text[:start]
                  + json.dumps(new_data, ensure_ascii=False).replace("<", "\\u003c")
                  + new_text[end:])
    assert normalized == old_text, "Blueprint rebuild changed more than meta.generated"
    return {"path": "blueprint/index.html", "field": "data.meta.generated",
            "reviewedValue": old_stamp, "rebuiltValue": new_stamp,
            "allOtherBytesIdentical": True}


source = Path(__file__).resolve().parent
manifest = json.loads((source / "final-manifest.json").read_text())
assert manifest["repository"] == "gexahedron/unit-vector-flows-lean"
assert manifest["featureBranch"] == "codex/proof-reduction-20261210-abd9"
compressed_parts = []
for item in manifest["parts"]:
    name = item["file"]
    assert Path(name).name == name and name.startswith("final.patch.xz.part-")
    value = (source / name).read_bytes()
    assert len(value) == item["size"]
    assert hashlib.sha256(value).hexdigest() == item["sha256"]
    compressed_parts.append(value)
compressed = b"".join(compressed_parts)
assert hashlib.sha256(compressed).hexdigest() == manifest["payloadSha256"]
patch = lzma.decompress(compressed)
assert hashlib.sha256(patch).hexdigest() == manifest["patchSha256"]
temporary = Path(tempfile.mkdtemp(prefix="proof-reduction-abd9-final-"))
patch_path = temporary / "reviewed.patch"
patch_path.write_bytes(patch)
historical_raw = manifest["historicalCommitRaw"].encode()

git("fetch", "origin", manifest["base"], manifest["featureBranch"], capture=False)
remote_head = git("ls-remote", "origin", "refs/heads/" + manifest["featureBranch"]).split()[0]
assert remote_head == manifest["expectedFeatureHead"], ("Feature branch moved", remote_head)
assert git("rev-parse", remote_head + "^{tree}") == manifest["expectedPreviousTree"]
# Preserve the actual local first-pass commit cited by the historical reviews.
# Its identical tree has already been published and fetched through remote_head.
historical = subprocess.check_output(["git", "hash-object", "-w", "-t", "commit", "--stdin"],
                                     input=historical_raw).decode().strip()
assert historical == manifest["historicalCommit"]
assert git("rev-parse", historical + "^{tree}") == manifest["expectedPreviousTree"]
assert git("show", "-s", "--format=%P", historical) == manifest["historicalBase"]

git("checkout", "--detach", manifest["base"], capture=False)
git("apply", "--check", "--index", str(patch_path), capture=False)
git("apply", "--index", str(patch_path), capture=False)
assert git("write-tree") == manifest["expectedTree"]
changed = git("diff", "--cached", "--name-only", manifest["base"]).splitlines()
assert all(name in {"README.md", "leftover_plan.md"}
           or name.startswith(("blueprint/", "paper/v2_simplified_main/")) for name in changed)
assert not git("diff", "--cached", "--name-only", manifest["base"], "--",
               "JainFirst", "tools/lean", "ci/lean", ".github", "lean-toolchain", "lake-manifest.json")
for name in ["blueprint/build.py", "blueprint/template.html", "blueprint/organized_layout.py"]:
    assert not git("diff", "--cached", manifest["base"], "--", name)

before_data = json.loads(git("show", manifest["base"] + ":blueprint/milestones.json"))
data = json.loads(Path("blueprint/milestones.json").read_text())
before = {node["id"]: node for node in before_data["nodes"]}
after = {node["id"]: node for node in data["nodes"]}
retired = set(manifest["retiredOpen"])
assert len(retired) == 15 and set(after) == set(before) - retired
assert all(before[key]["status"] == "open" for key in retired)
for key, node in after.items():
    for field in ["statement", "assumptions", "status", "witnesses", "conditionalOn", "files", "title", "group"]:
        assert node.get(field) == before[key].get(field), (key, field)

def ancestors(nodes):
    result = {}
    visiting = set()
    def visit(key):
        assert key in nodes and key not in visiting
        if key not in result:
            visiting.add(key)
            reached = set()
            for dependency in nodes[key]["needs"]:
                reached.add(dependency)
                reached.update(visit(dependency))
            visiting.remove(key)
            result[key] = reached
        return result[key]
    for key in nodes:
        visit(key)
    return result

old_closure, new_closure = ancestors(before), ancestors(after)
assert all(new_closure[key] == old_closure[key] - retired for key in after)
binding = data["meta"]["derivedWitnessBindings"]["homotopyRelativeParameter"]
assert binding["singleChoiceRequired"] and not binding["newHypothesis"]
assert binding["inputs"] == before["continuation-analysis--parameter-regularity"]["needs"]
reviewed_inputs = set(binding["reviewedAnalyticInputs"])
assert len(reviewed_inputs) == 7
assert reviewed_inputs <= old_closure["continuation-analysis--parameter-regularity"]
assert all(reviewed_inputs <= new_closure[key] for key in after
           if "continuation-analysis--parameter-regularity" in old_closure[key])
for name, expected in manifest["paperSha256"].items():
    assert hashlib.sha256(Path(name).read_bytes()).hexdigest() == expected

subprocess.run(["python3", "blueprint/build.py"], check=True)
rebuilt_changes = git("diff", "--name-only").splitlines()
assert set(rebuilt_changes) <= {"blueprint/index.html"}, rebuilt_changes
rebuild_metadata = None
if rebuilt_changes:
    reviewed = subprocess.check_output(["git", "show", ":blueprint/index.html"])
    rebuilt = Path("blueprint/index.html").read_bytes()
    rebuild_metadata = verify_timestamp_only_rebuild(reviewed, rebuilt)
    git("restore", "--worktree", "--", "blueprint/index.html", capture=False)
git("diff", "--exit-code", capture=False)
counts = {"nodes": len(after), **Counter(node["status"] for node in after.values()),
          "edges": sum(len(node["needs"]) for node in after.values())}
assert counts == manifest["counts"], counts
assert git("write-tree") == manifest["expectedTree"]

git("config", "user.name", "github-actions[bot]", capture=False)
git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com", capture=False)
commit = git("commit-tree", manifest["expectedTree"], "-p", manifest["base"],
             "-p", remote_head, "-p", historical, "-m",
             "proof: remove fifteen Open obligations and preserve concurrent formalizations")
git("push", "origin", commit + ":refs/heads/" + manifest["featureBranch"], capture=False)
assert git("ls-remote", "origin", "refs/heads/" + manifest["featureBranch"]).split()[0] == commit
receipt = {"status": "pass", "base": manifest["base"], "commit": commit,
           "tree": manifest["expectedTree"], "counts": counts,
           "retiredOpen": sorted(retired), "newActions": 0, "statusPromotions": 0,
           "survivingContractsAndPrerequisiteClosuresPreserved": True,
           "singleCommonRelativeParameterRetained": True,
           "payloadSha256": manifest["payloadSha256"],
           "historicalCommitPreserved": historical,
           "unchangedBlueprintBuild": True, "productionSourcesUnchanged": True,
           "rebuildTimestampComparison": rebuild_metadata}
print(json.dumps(receipt, indent=2), flush=True)
summary = os.environ.get("GITHUB_STEP_SUMMARY")
if summary:
    with open(summary, "a") as stream:
        stream.write("## Fifteen-obligation reduction published\n\n```json\n" + json.dumps(receipt, indent=2) + "\n```\n")


