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
manifest = json.loads((source / "manifest.json").read_text())
assert manifest["repository"] == "gexahedron/unit-vector-flows-lean"
assert manifest["featureBranch"] == "codex/proof-reduction-20261210-abd9"
parts = []
for item in manifest["parts"]:
    name = item["file"]
    assert Path(name).name == name and name.startswith("payload.patch.xz.part-")
    value = (source / name).read_bytes()
    assert len(value) == item["size"]
    assert hashlib.sha256(value).hexdigest() == item["sha256"]
    parts.append(value)
compressed = b"".join(parts)
assert hashlib.sha256(compressed).hexdigest() == manifest["payloadSha256"]
patch = lzma.decompress(compressed)
assert hashlib.sha256(patch).hexdigest() == manifest["patchSha256"]
temporary = Path(tempfile.mkdtemp(prefix="proof-reduction-abd9-"))
patch_path = temporary / "reviewed.patch"
patch_path.write_bytes(patch)

git("fetch", "origin", manifest["base"], manifest["featureBranch"], capture=False)
remote_head = git("ls-remote", "origin", "refs/heads/" + manifest["featureBranch"]).split()[0]
assert remote_head == manifest["expectedFeatureHead"], ("Feature branch moved", remote_head)
git("checkout", "--detach", manifest["base"], capture=False)
git("apply", "--check", "--index", str(patch_path), capture=False)
git("apply", "--index", str(patch_path), capture=False)
assert git("write-tree") == manifest["expectedTree"]

# The patch is confined to the reviewed proof metadata, prose and evidence.
changed = git("diff", "--cached", "--name-only", manifest["base"]).splitlines()
assert all(name in {"README.md", "leftover_plan.md"}
           or name.startswith(("blueprint/", "paper/v2_simplified_main/")) for name in changed)
assert not git("diff", "--cached", "--name-only", manifest["base"], "--",
               "JainFirst", "tools/lean", "ci/lean", ".github", "lean-toolchain", "lake-manifest.json")
for path in ["blueprint/build.py", "blueprint/template.html", "blueprint/organized_layout.py"]:
    assert not git("diff", "--cached", manifest["base"], "--", path)

subprocess.run(["python3", "blueprint/build.py"], check=True)
# The unchanged builder records its wall-clock time in the HTML. Compare its
# complete output with the reviewed index, allowing only that exact JSON field;
# restore the reviewed generated file only after this equivalence is established.
rebuilt_changes = git("diff", "--name-only").splitlines()
assert set(rebuilt_changes) <= {"blueprint/index.html"}, rebuilt_changes
rebuild_metadata = None
if rebuilt_changes:
    reviewed_html = subprocess.check_output(["git", "show", ":blueprint/index.html"])
    rebuilt_html = Path("blueprint/index.html").read_bytes()
    rebuild_metadata = verify_timestamp_only_rebuild(reviewed_html, rebuilt_html)
    git("restore", "--worktree", "--", "blueprint/index.html", capture=False)
git("diff", "--exit-code", capture=False)
data = json.loads(Path("blueprint/milestones.json").read_text())
counts = {"nodes": len(data["nodes"]), **Counter(node["status"] for node in data["nodes"]),
          "edges": sum(len(node["needs"]) for node in data["nodes"])}
assert counts == manifest["counts"], counts
assert git("write-tree") == manifest["expectedTree"]

git("config", "user.name", "github-actions[bot]", capture=False)
git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com", capture=False)
commit = git("commit-tree", manifest["expectedTree"], "-p", manifest["base"],
             "-p", manifest["expectedFeatureHead"], "-m",
             "proof: remove nine further Open obligations and clarify the manuscript")
# No force update and no main write: the old feature head is an explicit parent.
git("push", "origin", commit + ":refs/heads/" + manifest["featureBranch"], capture=False)
assert git("ls-remote", "origin", "refs/heads/" + manifest["featureBranch"]).split()[0] == commit
receipt = {"status": "pass", "base": manifest["base"], "commit": commit,
           "tree": manifest["expectedTree"], "counts": counts,
           "payloadSha256": manifest["payloadSha256"],
           "unchangedBlueprintBuild": True, "productionSourcesUnchanged": True,
           "rebuildTimestampComparison": rebuild_metadata}
print(json.dumps(receipt, indent=2), flush=True)
summary = os.environ.get("GITHUB_STEP_SUMMARY")
if summary:
    with open(summary, "a") as stream:
        stream.write("## Reviewed proof reduction published\n\n```json\n" + json.dumps(receipt, indent=2) + "\n```\n")
