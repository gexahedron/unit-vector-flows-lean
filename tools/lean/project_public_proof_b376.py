#!/usr/bin/env python3
"""Make a local, non-restorable proof projection after independent raw acceptance.

Source review of this exact script must precede execution. The output is a local
candidate: neither the raw review nor this program authorizes publication.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import stat
import subprocess

COMMIT = "863f809080d7226119f55e3000227c1b39029333"
ACTION = "capped-weights--continuation-moving-track-labels"
PREFIX = "JainFirst.Unconditional.ContinuationMovingCoefficientLabels."
ROOTS = [PREFIX + name for name in ("Geometry", "NativeView", "OriginalContract", "Audit")]
SOURCE_HASHES = dict(zip(ROOTS, [
    "8019ed199f8f5f49b4eb74437c059a7916db884a4e8fe40f57f7c04bc18efc57",
    "f2ab5454e3ba4d4613b1cb67be76ff3cab2abcc18cad9a5065b885c62708c672",
    "8b9248244b0c6eb111b0139de2d8b69837e560ea7779d0a8ced96509fd867b09",
    "9be5b32cb5012c37be4a45549dc8821e8ffa99da02300d5deeee9d3c9c4e324a",
]))
FACETS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
VERIFIER = "5b2c88ec217bf119832ce6687a5d2b35a00bff65f175e54409d25c1e748dee2d"
VERIFIER_PATH = "tools/lean/verify_continuation_moving_labels_b376.py"
EXPECTED_PATH = "docs/validation/continuation-moving-labels-b376/audit-expected-heads.json"
PUBLIC_CONFIGS = (
    "lean-toolchain", "lakefile.toml", "lake-manifest.json",
    "ci/lean/contributions/continuation-moving-labels-b376.json", EXPECTED_PATH,
)
DEPENDENCIES = (
    "JainFirst.Pairwise.NativeCylindricalBrokenCharactersTrace",
    "JainFirst.Pairwise.NativeCylindricalBrokenCharactersBackground",
    "JainFirst.Pairwise.NativeGraphCylinder",
    "JainFirst.Pairwise.NativeCylindricalBrokenCharactersUpper",
    "JainFirst.Pairwise.NativeGraphImageCoefficients",
    "JainFirst.Pairwise.NativeImageCylinderCoefficients",
    "JainFirst.Pairwise.NativeCylindricalBrokenCharacters",
    "JainFirst.Unconditional.ContinuationLevelClass.FinitePhysicalSewing",
    "JainFirst.Pairwise.NativeRelativeContinuationMovingSelected",
)
ROW_FIELDS = {
    "PUBLIC": {"name", "module", "kind", "level_parameters", "type_fingerprint", "type"},
    "CONTRACT": {"name", "module", "body_fingerprint", "body"},
    "AXIOMS": {"type", "name", "module", "kind", "private", "exported", "required_public", "type_fingerprint", "axioms"},
    "ORIGIN": {"module", "declarations", "private", "exported", "required_public", "required_theorems", "required_definitions", "required_inductives", "distinct_axioms"},
    "TOTAL": {"modules", "declarations", "private", "exported", "required_public", "required_theorems", "required_definitions", "required_inductives", "allowed_axioms", "distinct_axioms"},
}
MARKER = re.compile(r"CONTINUATION_MOVING_LABELS_(PUBLIC|CONTRACT|AXIOMS|ORIGIN|TOTAL) (\{.*\})$")
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
DIGEST = re.compile(r"[0-9a-f]{64}")
SENSITIVE = re.compile(
    rb"/(?:home|workspace|tmp|Users|root|mnt|opt|etc|var)/|(?<![A-Za-z0-9_])[A-Za-z]:[\\\\/][^\x00-\x20\x7f]"
    rb"|(?:github_pat_|gh[pousr]_)[A-Za-z0-9_]{20,}|-----BEGIN [A-Z ]*PRIVATE KEY-----"
    rb"|(?:LEAN_PATH|LEAN_SRC_PATH|PATH)="
)
DRIVE_PREFIX = re.compile(rb"(?<![A-Za-z0-9_])[A-Za-z]:[\\\\/]")
# Lean's src/library/module.cpp at the pinned compiler commit: 5 magic bytes,
# version and flags, 33 version-string bytes, 40 build-hash bytes. Address follows.
HEADER = b"olean\x02\x01" + b"4.36.0".ljust(33, b"\0") + b"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MAX_FILE, MAX_TOTAL = 64 * 1024 * 1024, 256 * 1024 * 1024


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n").encode()


def parse(data):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, "Duplicate JSON field")
            result[key] = value
        return result
    return json.loads(data, object_pairs_hook=unique, parse_constant=lambda _: require(False, "Nonfinite JSON"))


def relative(name):
    require(isinstance(name, str) and name and not name.startswith("/"), "Invalid relative member")
    require("\\" not in name and all(part not in ("", ".", "..") for part in name.split("/")), "Unsafe member")
    return name


def public_scan(data):
    require(SENSITIVE.search(data) is None, "Public candidate contains a host-path or credential-pattern hit; investigate without editing artifact bytes")
    for endian in ("utf-16-le", "utf-16-be"):
        for word in ("home", "workspace", "tmp", "Users", "root", "mnt", "opt", "etc", "var"):
            require(("/" + word + "/").encode(endian) not in data, "Public candidate contains an encoded host-path pattern")


class Inputs:
    def __init__(self, roots):
        self.roots, self.saved, self.total = roots, {}, 0

    def read(self, path):
        path = Path(path).absolute()
        root = next((root for root in self.roots if path.is_relative_to(root)), None)
        require(root is not None, "Input outside explicit roots")
        cursor = root
        for part in path.relative_to(root).parts:
            cursor = cursor / part
            require(not cursor.is_symlink(), "Symlink input rejected")
        with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
            before = os.fstat(stream.fileno())
            require(stat.S_ISREG(before.st_mode) and before.st_size <= MAX_FILE, "Nonregular or oversized input")
            data = stream.read(MAX_FILE + 1)
            after = os.fstat(stream.fileno())
        stamp = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
        require(stamp(before) == stamp(after) and len(data) == before.st_size, "Input changed during read")
        if path in self.saved:
            require(self.saved[path] == (stamp(after), sha(data)), "Input changed during projection")
        else:
            self.saved[path] = (stamp(after), sha(data))
            self.total += len(data)
            require(self.total <= MAX_TOTAL, "Input byte bound exceeded")
        return data

    def stable(self):
        for path in list(self.saved):
            self.read(path)


def write_new(folder, files):
    for name, data in sorted(files.items()):
        target = folder / relative(name)
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as stream:
            stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
        require(target.read_bytes() == data, "Written projection bytes differ")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("repo", "build", "run", "verifier-report", "raw-review", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--raw-review-sha256", required=True)
    parser.add_argument("--reviewed-projector-sha256", required=True)
    args = parser.parse_args()
    repo, build, run = args.repo.resolve(), args.build.resolve(), args.run.resolve()
    out = args.output.absolute()
    require(run.parent == build / "common-ci/runs" and run.name.isdigit(), "Expected one genuine common run")
    require(out.parent.resolve() == build and re.fullmatch(r"public-proof-projection-863f8090-[A-Za-z0-9-]+", out.name), "Output must be a new bounded build child")
    require(not out.exists() and not out.is_symlink(), "Refusing output overwrite")
    inputs = Inputs((repo, build))
    self_bytes = inputs.read(Path(__file__).resolve())
    require(sha(self_bytes) == args.reviewed_projector_sha256, "Projector differs from reviewed source")
    raw = {}
    for name in ("plan.json", "invocation.json", "strict-results.json", "strict-inherited.json", "driver.log", "plan-driver.log"):
        raw["run/" + name] = inputs.read(run / name)
    plan, invocation, strict = [parse(raw["run/" + name]) for name in ("plan.json", "invocation.json", "strict-results.json")]
    require(plan["source_commit"] == COMMIT and plan["source_sha256"] == SOURCE_HASHES, "Wrong proof revision")
    require(invocation["status"] == "finished" and invocation["exit_code"] == 0, "Common run has not fully passed")
    for name in ("qualification.json", "runtime-qualification.json", "run_common_fresh.py", "qualified_build.py", "import_parser.py"):
        raw["control/" + name] = inputs.read(build / name)
    for name in ("ci.py", "lean_gate.py", "verify_continuation_moving_labels_b376.py"):
        raw["control/" + name] = inputs.read(repo / "tools/lean" / name)
    require(sha(raw["control/verify_continuation_moving_labels_b376.py"]) == VERIFIER, "Unreviewed raw verifier")
    raw["review/verifier-report.json"] = inputs.read(args.verifier_report.resolve())
    raw["review/raw-independent-review.json"] = inputs.read(args.raw_review.resolve())
    require(sha(raw["review/raw-independent-review.json"]) == args.raw_review_sha256, "Independent review hash mismatch")
    review = parse(raw["review/raw-independent-review.json"])
    require(review["schema"] == "b376-local-raw-evidence-review/v1" and review["status"] == "passed", "Independent raw review has not passed")
    require(review["action"] == ACTION and review["source_commit"] == COMMIT and review["run_id"] == run.name, "Wrong reviewed action/revision/run")
    require(review["verifier_sha256"] == VERIFIER and review["compiler_sha256"] == COMPILER and review["source_sha256"] == SOURCE_HASHES, "Review identity mismatch")
    require(set(review["fresh_roots"]) == set(ROOTS) and len(review["fresh_roots"]) == 4 and review["output_count"] == 24, "Review has wrong fresh scope")
    require(review["final_publication_diff_review"] == "pending" and review["public_disclosure_review"] == "pending" and review["publication_authorized"] is False, "Raw review must not masquerade as publication approval")
    for module in ROOTS:
        raw["run/logs/" + module + ".log"] = inputs.read(run / "logs" / (module + ".log"))
    bindings = {name: sha(raw["run/" + name]) for name in ("plan.json", "invocation.json", "strict-results.json", "strict-inherited.json")}
    bindings.update({"audit.log": sha(raw["run/logs/" + ROOTS[-1] + ".log"]), "qualification.json": sha(raw["control/qualification.json"]), "runtime-qualification.json": sha(raw["control/runtime-qualification.json"]), "verifier-report.json": sha(raw["review/verifier-report.json"])})
    require(review["raw_record_sha256"] == bindings, "Independent review does not bind these exact raw records")
    qualification = parse(raw["control/qualification.json"])
    require(qualification["runtime_qualification_sha256"] == bindings["runtime-qualification.json"], "Unbound runtime qualification")
    del qualification
    require(set(invocation["fresh_dependencies"]) == set(DEPENDENCIES), "Unexpected dependency receipts")
    for module in DEPENDENCIES:
        data = inputs.read(build / "receipts" / (module + ".json"))
        require(sha(data) == invocation["fresh_dependencies"][module]["sha256"], "Dependency receipt changed")
        raw["dependencies/" + module + ".json"] = data
        log = inputs.read(build / "logs" / (module + ".log"))
        require(sha(log) == parse(data)["log_sha256"], "Dependency log changed")
        raw["dependencies/" + module + ".log"] = log
    checker = runpy.run_path(str(repo / VERIFIER_PATH), run_name="reviewed_raw_verifier")
    verified = checker["verify"](repo, build, run)
    require(verified == parse(raw["review/verifier-report.json"]), "Stored verifier report differs from current full verification")
    require(verified["source_commit"] == COMMIT and verified["fresh_output_count"] == 24 and verified["audit"] == review["audit"], "Wrong fresh result or actual audit totals")

    public, public_inputs, artifacts, inspections = {}, [], [], []
    string_count = 0
    drive_count = 0
    for name in [module.replace(".", "/") + ".lean" for module in ROOTS] + list(PUBLIC_CONFIGS):
        committed = subprocess.check_output(["git", "show", COMMIT + ":" + name], cwd=repo, env=dict(os.environ, GIT_NO_LAZY_FETCH="1"))
        require(committed == inputs.read(repo / name), "Public source/config differs from durable commit")
        public_scan(committed)
        public["source/" + name] = committed
        public_inputs.append({"path": name, "bytes": len(committed), "sha256": sha(committed), "git_blob_sha1": hashlib.sha1(b"blob " + str(len(committed)).encode() + b"\0" + committed).hexdigest()})
    records = {record["module"]: record for record in strict["records"]}
    for module in ROOTS:
        record = records[module]
        for suffix in FACETS:
            member = "artifacts/" + module.replace(".", "/") + suffix
            run_name = "strict/" + module.replace(".", "/") + suffix
            data = inputs.read(run / run_name)
            require(sha(data) == record["outputs_sha256"][run_name], "Original facet differs from fresh receipt")
            public_scan(data)
            inspection = {"module": module, "facet": suffix, "sha256": sha(data), "bytes": len(data)}
            inspection["raw_drive_prefix_candidates"] = []
            for match in DRIVE_PREFIX.finditer(data):
                drive_count += 1
                require(drive_count <= 10000, "Drive-prefix candidate bound exceeded")
                inspection["raw_drive_prefix_candidates"].append({"offset": match.start(), "prefix_hex": match.group().hex(), "context_hex": data[max(0, match.start() - 16):match.end() + 32].hex(), "independent_classification_required": True})
            if suffix == ".ilean":
                structured = parse(data)
                require(set(structured) == {"decls", "directImports", "module", "references", "version"} and structured["module"] == module and structured["version"] == 5, "Unexpected ilean schema/module")
                public_scan(canonical(structured))
                inspection["structured_metadata"] = {"schema_keys": sorted(structured), "module": module, "version": 5, "declarations": len(structured["decls"]), "references": len(structured["references"])}
            else:
                require(data.startswith(HEADER), "Unexpected compacted facet header")
                inspection["structured_metadata"] = {"format": "olean", "format_bytes": [2, 1], "version": "4.36.0", "compiler_commit": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"}
            inspection["printable_ascii_strings"] = []
            for match in re.finditer(rb"[ -~]{4,}", data):
                string_count += 1
                require(string_count <= 50000 and len(match.group()) <= 1024 * 1024, "Inspection string bound exceeded")
                inspection["printable_ascii_strings"].append({"offset": match.start(), "value": match.group().decode("ascii")})
            inspections.append(inspection)
            public[member] = data
            artifacts.append({"path": member, "module": module, "facet": suffix, "bytes": len(data), "sha256": sha(data), "source_sha256": SOURCE_HASHES[module], "compiler_sha256": COMPILER})

    audit_rows, audit_index = [], []
    audit_log = raw["run/logs/" + ROOTS[-1] + ".log"]
    for line in audit_log.decode("utf-8").splitlines():
        match = MARKER.search(line)
        if not match:
            require("CONTINUATION_MOVING_LABELS_" not in line, "Malformed or unrecognized mathematical audit row")
            continue
        kind, original_json = match.groups()
        row = parse(original_json)
        require(set(row) == ROW_FIELDS[kind], "Unexpected mathematical row fields")
        public_scan(canonical(row))
        encoded = canonical({"kind": kind, "row": row})
        audit_rows.append(encoded)
        item = {"index": len(audit_rows) - 1, "kind": kind, "row_sha256": sha(encoded), "raw_json_sha256": sha(original_json.encode()), "raw_line_sha256": sha(line.encode())}
        for field in ("type", "body"):
            if field in row:
                item[field + "_sha256"] = sha(row[field].encode())
        audit_index.append(item)
    counts = dict(Counter(item["kind"] for item in audit_index))
    require(counts == {"PUBLIC": 34, "CONTRACT": 9, "AXIOMS": verified["audit"]["declarations"], "ORIGIN": 3, "TOTAL": 1}, "Audit projection lost rows")
    public["audit/rows.jsonl"] = b"".join(audit_rows)
    public["audit/index.json"] = canonical({"raw_log_sha256": sha(audit_log), "rows_sha256": sha(public["audit/rows.jsonl"]), "counts": counts, "rows": audit_index})
    closure = invocation["transitive_source_sha256_before"]
    require(all(MODULE.fullmatch(name) and DIGEST.fullmatch(digest) for name, digest in closure.items()), "Nonpublic source-closure identifiers")
    public["source-closure.json"] = canonical({"module_sha256": closure})
    public["projector.py"] = self_bytes
    local_inspection = canonical({"schema": "b376-local-facet-inspection/v1", "source_commit": COMMIT, "run_id": run.name, "facets": inspections, "limitations": "Header/schema checks and printable/path-pattern scans are supplementary; independent complete content/provenance review remains required. No opaque-data absence guarantee is made.", "publication_authorized": False})
    require(len(local_inspection) <= 16 * 1024 * 1024, "Inspection report bound exceeded")
    raw["review/facet-inspection.json"] = local_inspection
    omitted = [{"id": name, "bytes": len(data), "sha256": sha(data), "included": False} for name, data in sorted(raw.items())]
    manifest = {"schema": "b376-public-proof-projection/v1", "kind": "non-restorable-public-proof-evidence-projection", "producer": "local-common-fresh-run", "action": ACTION, "source_commit": COMMIT, "run_id": run.name, "compiler_sha256": COMPILER, "verifier_sha256": VERIFIER, "projector_sha256": sha(self_bytes), "independent_raw_review_sha256": args.raw_review_sha256, "raw_evidence_and_original_contract_review": "passed", "public_disclosure_review": "pending", "final_publication_diff_review": "pending", "publication_authorized": False, "fresh_roots": ROOTS, "fresh_output_count": 24, "source_sha256": SOURCE_HASHES, "public_inputs": public_inputs, "artifacts": artifacts, "audit_counts": counts, "audit_log_sha256": sha(audit_log), "omitted_raw_records": omitted, "public_payloads": [{"path": name, "bytes": len(data), "sha256": sha(data)} for name, data in sorted(public.items())]}
    public["manifest.json"] = canonical(manifest)
    public["README.md"] = ("# Public proof-evidence projection\n\nThis is a local candidate for the original moving-track coefficient-label action at source `" + COMMIT + "`. It contains the 24 unchanged facets of one fully passing common fresh run, four exact public proof sources, public configuration and scope manifests, and every actual mathematical audit row.\n\nThe projection has a distinct schema. It is not the raw compiler transcript, a standard common checkpoint, or a restorable dependency cache. It is not either historical progress/failure archive. No archive parts or raw host records are included.\n\nAudit rows retain every parsed mathematical field and their original order. Canonical UTF-8 JSON reserialization changes whitespace/key ordering only; types, bodies, names, fingerprints, and axioms are unchanged. The row index binds each projected row, original JSON substring, original log line, and type/body string by SHA256. The entire original compiler log has its separate SHA256.\n\nAll raw common records, logs, qualification and runtime inventories, dependency receipts, local harness bodies, independent raw review, verifier result, and facet inspection report are retained locally. Their hashes and explicit `included=false` records are published here. This public folder alone cannot rerun the private raw-record verifier. A fresh build can use the public repository revision, pinned dependencies and normal common build tools.\n\nThe raw evidence and original contract have passed the bound independent review. Concrete public content/disclosure review and final publication-diff review remain pending; this extractor does not authorize publication or change the blueprint action status. The producer is local, with no claim that a hosted workflow produced these facets.\n").encode()
    manifest["public_payloads"] = [{"path": name, "bytes": len(data), "sha256": sha(data)} for name, data in sorted(public.items()) if name != "manifest.json"]
    public["manifest.json"] = canonical(manifest)
    for data in public.values():
        public_scan(data)
    require(sum(map(len, public.values())) <= 64 * 1024 * 1024, "Public byte bound exceeded")
    require(sum(map(len, raw.values())) <= MAX_TOTAL, "Local raw preservation bound exceeded")
    inputs.stable()
    out.mkdir(mode=0o700)
    (out / "local-raw").mkdir(mode=0o700)
    (out / "public").mkdir(mode=0o755)
    write_new(out / "local-raw", raw)
    write_new(out / "public", public)
    inputs.stable()
    receipt = {"schema": "b376-local-proof-projection-receipt/v1", "source_commit": COMMIT, "run_id": run.name, "projector_sha256": sha(self_bytes), "raw_review_sha256": args.raw_review_sha256, "public_manifest_sha256": sha(public["manifest.json"]), "public_files": [{"path": name, "bytes": len(data), "sha256": sha(data)} for name, data in sorted(public.items())], "raw_files": omitted, "publication_authorized": False}
    write_new(out, {"LOCAL-RECEIPT.json": canonical(receipt)})
    print(json.dumps({"status": "local-candidate-created", "public_file_count": len(public), "original_facets": 24, "manifest_sha256": receipt["public_manifest_sha256"], "publication_authorized": False}))


if __name__ == "__main__":
    main()
