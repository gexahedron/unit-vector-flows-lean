#!/usr/bin/env python3
"""Package successful exact-source section evidence without predecessor caches."""
import argparse, gzip, hashlib, io, json, pathlib, subprocess, sys, tarfile, zipfile

def sha(data):
    return hashlib.sha256(data).hexdigest()

def require(ok, message):
    if not ok:
        raise ValueError(message)

def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

p = argparse.ArgumentParser()
p.add_argument("archive", type=pathlib.Path)
p.add_argument("review_inputs", type=pathlib.Path)
p.add_argument("provider_job", type=pathlib.Path)
p.add_argument("workflow_binding", type=pathlib.Path)
p.add_argument("output", type=pathlib.Path)
a = p.parse_args()
verifier = pathlib.Path(__file__).with_name("verify_section_evidence.py")
result = subprocess.run([sys.executable, str(verifier), str(a.archive), str(a.review_inputs)],
                        check=True, capture_output=True, text=True)
review = json.loads(result.stdout)
inputs = json.loads(a.review_inputs.read_bytes())
job = json.loads(a.provider_job.read_bytes())
binding = json.loads(a.workflow_binding.read_bytes())
spec = inputs["spec"]
require(job["run_id"] == inputs["run_id"] and job["conclusion"] == "success", "Provider job does not match the successful run")
require(binding["workflow_commit"] == review["workflow_commit"], "Executed workflow commit differs")
require(binding["helper_commit"] == inputs["helper_commit"], "Executed helper identity differs")
require(inputs["helper_commit"] in binding["commit_parents"], "Workflow merge does not retain the helper parent")
workflow_entry = next(x for x in inputs["helper_entries"] if "/workflows/" in x["path"])
require(binding["workflow_blob_sha"] == workflow_entry["sha"], "Executed workflow blob differs")
require(not a.output.exists() or not any(a.output.iterdir()), "Refusing to overwrite an existing evidence packet")
a.output.mkdir(parents=True, exist_ok=True)

def save(name, data):
    dest = a.output / name
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(data)

def save_json(name, data):
    save(name, encoded(data))

with zipfile.ZipFile(a.archive) as z:
    obj = lambda name: json.loads(z.read(name))
    candidate = obj("relative-homotopy-acceptance-candidate.json")
    audit = spec["audits"][0]
    rows, origins, totals = [], [], []
    for line in z.read("logs/" + audit["audit_module"] + ".log").decode().splitlines():
        for key, target in [("audit_record_prefix", rows), ("audit_origin_prefix", origins), ("audit_total_prefix", totals)]:
            marker = audit[key] + " "
            if marker in line:
                target.append(json.loads(line.split(marker, 1)[1]))
                break
    require(len(totals) == 1, "Missing complete origin summary")
    totals[0]["distinct_axioms"] = sorted(totals[0]["distinct_axioms"])
    require(totals[0] == review["actual_origin_audit"], "Packaged origin summary differs from independent check")
    save("origin-axioms.jsonl", b"".join((json.dumps(r, sort_keys=True, separators=(",", ":")) + "\n").encode() for r in rows))
    save_json("origin-summary.json", {"total": totals[0], "origins": origins})
    save_json("public-head-inventory.json", audit["required_heads"])
    save_json("source-replay-validation.json", candidate["source_replay_validation"])
    save_json("strict-candidate.json", candidate)
    original_manifest = z.read("manifest.json")
    save_json("source-artifact-manifest-identity.json", {
        "schema": "relative-section-original-manifest-identity/v1",
        "provider_artifact_id": inputs["provider"]["id"],
        "provider_artifact_bytes": inputs["provider"]["size_in_bytes"],
        "provider_artifact_digest": inputs["provider"]["digest"],
        "archive_download_url": inputs["provider"]["archive_download_url"],
        "archive_member": "manifest.json",
        "manifest_bytes": len(original_manifest),
        "manifest_sha256": sha(original_manifest),
        "manifest_entries": len(obj("manifest.json")["files"]),
        "run_id": inputs["run_id"],
        "proof_source_commit": spec["source_commit"],
        "scope": "The complete manifest remains inside the digest-pinned original artifact. This packet preserves its identity only. The unchanged verifier still validates every original manifest entry and all corresponding bytes; no verification check is omitted.",
    })
    for name in ["audit-summary.json", "ci-prepare.json", "checkpoint-adoption.json"]:
        save(name, z.read(name))
    members = sorted("%s/%s.%s" % (kind, module, suffix)
                     for module in spec["targets"]
                     for kind, suffix in [("receipts", "json"), ("logs", "log")])
    with (a.output / "owned-compiler-evidence.tar.gz").open("wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as compressed:
            with tarfile.open(fileobj=compressed, mode="w|") as tar:
                for name in members:
                    data = z.read(name)
                    info = tarfile.TarInfo(name)
                    info.size, info.mode, info.mtime = len(data), 0o644, 0
                    tar.addfile(info, io.BytesIO(data))
    save_json("owned-compiler-evidence-index.json", {
        name: {"bytes": len(z.read(name)), "sha256": sha(z.read(name))} for name in members
    })

for name, data in [("provider-run.json", inputs["run"]), ("provider-job.json", job),
                   ("provider-artifact.json", inputs["provider"]),
                   ("executed-workflow-binding.json", binding), ("expected-sources.json", spec),
                   ("independent-review-inputs.json", inputs), ("independent-review-output.json", review)]:
    save_json(name, data)
save("verify_section_evidence.py", verifier.read_bytes())
save("build_section_evidence_packet.py", pathlib.Path(__file__).read_bytes())
save_json("acceptance.json", {
    "schema": "relative-continuation-section-module-evidence/v1",
    "status": "strict-module-evidence-passed; independent-mathematical-review-record-required",
    "proof_source_commit": spec["source_commit"],
    "helper_commit": inputs["helper_commit"],
    "workflow_commit": review["workflow_commit"],
    "run_id": inputs["run_id"],
    "fresh_strict_roots": len(spec["targets"]),
    "actual_origin_audit": review["actual_origin_audit"],
    "compiler_sha256": candidate["compiler_sha256"],
    "whole_action_acceptance": False,
    "scope": "Exact conditional module statements and originating declaration audit. The original paper-level continuation construction is not declared complete by this evidence packet.",
    "provider_artifact": {
        "id": inputs["provider"]["id"],
        "bytes": inputs["provider"]["size_in_bytes"],
        "digest": inputs["provider"]["digest"],
        "archive_download_url": inputs["provider"]["archive_download_url"],
    },
})
readme = f"""# Relative continuation section evidence

This packet binds the exact conditional section modules at `{spec["source_commit"]}`
to successful GitHub Actions run {inputs["run_id"]}, helper `{inputs["helper_commit"]}`,
and the executed workflow merge `{review["workflow_commit"]}`.

All {len(spec["targets"])} owned roots were compiled freshly by the pinned Lean 4.36.0
compiler with warnings as errors. The complete actual-origin audit includes private
and generated declarations as well as all required public heads. Its recursive axiom
allowlist is `propext`, `Classical.choice`, and `Quot.sound`.

The provider artifact metadata retains the digest and stable download API address of
the complete original artifact. This compact packet includes every owned strict
receipt and compiler log, their complete file index, every originating axiom record,
the public-head inventory, exact source and configuration hashes, recursive source
replay evidence, and the independent checker with its exact inputs and output.
Six-part Lean output hashes remain in the receipts; the complete original artifact
contains the corresponding output bytes. Predecessor cache payloads are omitted.

The full original artifact manifest remains inside that digest-pinned artifact.
`source-artifact-manifest-identity.json` records its exact digest, length and entry
count. The unchanged verifier checks every original manifest entry when given
the original ZIP; this compact representation omits no verification check.

## Independent reproduction

Download the exact artifact identified by `provider-artifact.json` and run:

```sh
python3 verify_section_evidence.py downloaded-artifact.zip independent-review-inputs.json
```

The checker verifies the provider digest, exact source and helper bytes, every archive
manifest entry, current-run strict receipts, all six output artifacts, cross-root
imports, recursive source replay, and the full origin/axiom inventory. The separately
recorded Git merge and workflow blob binding connects the executed workflow to the
published helper.

This evidence establishes the exact compiled conditional interfaces. Independent
mathematical review is recorded separately. `whole_action_acceptance` remains false;
this packet does not promote the broader paper-level action to a completed theorem.
"""
save("README.md", readme.encode())
files = {p.relative_to(a.output).as_posix(): {"bytes": p.stat().st_size, "sha256": sha(p.read_bytes())}
         for p in sorted(a.output.rglob("*")) if p.is_file()}
save_json("manifest.json", {"schema": "relative-continuation-section-evidence-packet/v1", "files": files})
print(json.dumps({"output": str(a.output), "files": len(files) + 1,
                  "bytes": sum(x["bytes"] for x in files.values()), "status": "compact-evidence-packet-created"}))
