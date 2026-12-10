#!/usr/bin/env python3
"""Inspect an authenticated compact receiver artifact; never compile or accept mathematics."""
import argparse
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import stat
import tarfile
import tempfile
import zipfile

MIB = 1024 ** 2
MAX_DISK = 96 * MIB  # Four MiB reserved for the inspector, provider input and derived report.
REPO = "gexahedron/unit-vector-flows-lean"
CONSUMER = "2f2b37e817ec62c0ddd4adf78523c8497eb0afff"
CONSUMER_RUN = 48497791914
PRODUCER = "eee48a87cfaa0058eb363337e95fc68340d22c84"
PRODUCER_RUN = 48494837910
PINS_SHA = "f71f94ccf174cdb4a9540a2b4897f83b343ad61b3016e9108d3f5b59fec6fea6"
CONTROL = {
    "receive-hosted-checkpoint.py": "69ab0c2a32e874475a3d0a84e899a9363548c5e09ac0d373caa8c94bbe1b0f11",
    "hosted-log-transport.py": "7dc473531b40a34f575945c879f5c0723a6b7b4a19129f0cc4d894dd91ef5b95",
    "parse-hosted-log-transport.js": "23e11eb8c4248de77d7388ac594fd5f2cdc79d54e12cb7bd329dd73cbd4460e0",
}
EXCLUDED = ["JainFirst.Unconditional.InitialRelativeChainLaw.Audit"] + [
    "JainFirst.Unconditional.NativeTrineIndexTwoBreaking." + n
    for n in ("Audit", "Breaking", "Check", "Input", "Isolation", "Profiles")]

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def hash_file(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        while data := stream.read(MIB):
            h.update(data)
    return h.hexdigest()

def unique(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, "Duplicate JSON key")
        out[key] = value
    return out

def decode(data):
    require(len(data) <= 64 * MIB, "JSON size bound")
    return json.loads(data, object_pairs_hook=unique,
                      parse_constant=lambda _: (_ for _ in ()).throw(ValueError("Nonfinite JSON")))

def safe(name):
    p = PurePosixPath(name)
    require(isinstance(name, str) and p.parts and not p.is_absolute()
            and p.as_posix() == name and ".." not in p.parts and "\\" not in name
            and not any(ord(c) < 32 or ord(c) == 127 for c in name), "Unsafe archive name")
    return p

def matches_module(path, module):
    path = path.replace("\\", "/")
    stem = module.replace(".", "/")
    return path.startswith(stem + ".") or ("/" + stem + ".") in path

def inspect(zip_path, metadata_path, output):
    metadata_raw = metadata_path.read_bytes()
    metadata = decode(metadata_raw)
    run, artifact = metadata["run"], metadata["artifact"]
    require(run["id"] == CONSUMER_RUN and run["run_attempt"] == 1
            and run["head_sha"] == CONSUMER and run["event"] == "push"
            and run["status"] == "completed" and run["conclusion"] == "success"
            and run["path"] == ".github/workflows/relative-chart-cover-push-reception-b80f.yml"
            and run["repository"]["full_name"] == REPO
            and run["head_repository"]["full_name"] == REPO, "Actual receiver provider mismatch")
    require(artifact["name"] == f"relative-homotopy-chart-cover-owned-b80f-{CONSUMER_RUN}-1"
            and artifact["expired"] is False
            and artifact["workflow_run"]["id"] == CONSUMER_RUN
            and artifact["workflow_run"]["head_sha"] == CONSUMER
            and artifact["workflow_run"]["head_branch"] ==
                "codex/relative-homotopy-chart-cover-receive-push-b80f",
            "Actual compact artifact provenance mismatch")
    require(zip_path.is_file() and not zip_path.is_symlink()
            and 0 < zip_path.stat().st_size <= 24 * MIB
            and zip_path.stat().st_size == artifact["size_in_bytes"]
            and "sha256:" + hash_file(zip_path) == artifact["digest"],
            "Complete compact ZIP byte digest/size mismatch")
    output = output.absolute()
    require(not os.path.lexists(output) and output.parent.is_dir()
            and not any(p.is_symlink() for p in (output.parent, *output.parent.parents)),
            "Output must be absent under real existing directories")
    stage = Path(tempfile.mkdtemp(prefix=".compact-inspection-", dir=output.parent))
    published = False
    total = zip_path.stat().st_size + len(metadata_raw)
    try:
        transport_dir = stage / "transport"
        records_dir = stage / "original"
        transport_dir.mkdir()
        records_dir.mkdir()
        expected_zip = set(CONTROL) | {"transport.json", "owned-evidence.tar.gz"}
        with zipfile.ZipFile(zip_path) as z:
            infos = z.infolist()
            require(len(infos) == 5 and {i.filename for i in infos} == expected_zip,
                    "Compact ZIP inventory differs from exact five reviewed outputs")
            require(sum(i.file_size for i in infos) <= 20 * MIB, "Compact payload exceeds20MiB")
            for info in infos:
                safe(info.filename)
                require(not info.is_dir() and stat.S_IFMT(info.external_attr >> 16)
                        in (0, stat.S_IFREG) and not info.flag_bits & 1
                        and info.orig_filename == info.filename,
                        "Linked, encrypted or nonregular ZIP entry")
                body = z.read(info)
                require(len(body) == info.file_size, "Truncated ZIP member")
                total += len(body)
                require(total <= MAX_DISK, "Owned100MiB staging budget exceeded")
                (transport_dir / info.filename).write_bytes(body)
        for name, expected in CONTROL.items():
            require(hash_file(transport_dir / name) == expected, "Reviewed consumer source differs")
        transport = decode((transport_dir / "transport.json").read_bytes())
        expected_consumer = {"GITHUB_REPOSITORY": REPO, "GITHUB_RUN_ID": str(CONSUMER_RUN),
                             "GITHUB_RUN_ATTEMPT": "1", "GITHUB_SHA": CONSUMER}
        require(transport["schema"] == "jain-b80f-log-transport/v1"
                and transport["consumer"] == expected_consumer
                and transport["actual_gate_roots"] == transport["owned_roots"] == 11
                and transport["proof_acceptance"] == "independent-review-required",
                "Transport identity/scope differs")
        archive = transport_dir / "owned-evidence.tar.gz"
        require(archive.stat().st_size <= 16 * MIB
                and archive.stat().st_size == transport["archive_bytes"]
                and hash_file(archive) == transport["archive_sha256"],
                "Complete owned evidence archive differs")
        actual = {}
        with archive.open("rb") as compressed, gzip.GzipFile(fileobj=compressed, mode="rb") as inflated:
            with tarfile.open(fileobj=inflated, mode="r|") as tar:
                for entry in tar:
                    p = safe(entry.name)
                    require(entry.isfile() and not entry.sparse and not entry.linkname
                            and entry.name not in actual and 0 <= entry.size <= 64 * MIB
                            and len(actual) < 200, "Unsafe or excessive owned tar member")
                    total += entry.size
                    require(total <= MAX_DISK, "Owned100MiB extraction budget exceeded")
                    target = records_dir.joinpath(*p.parts)
                    target.parent.mkdir(parents=True, exist_ok=True)
                    h, count = hashlib.sha256(), 0
                    with tar.extractfile(entry) as source, target.open("xb") as destination:
                        while body := source.read(MIB):
                            h.update(body)
                            count += len(body)
                            require(count <= entry.size, "Oversized tar stream")
                            destination.write(body)
                    require(count == entry.size, "Truncated tar member")
                    actual[entry.name] = {"bytes": count, "sha256": h.hexdigest()}
                padding = 0
                while body := tar.fileobj.read(MIB):
                    require(not any(body), "Nonzero bytes after owned tar end")
                    padding += len(body)
                require(padding >= 512 and padding % 512 == 0, "Incomplete owned tar padding")
        manifest = decode((records_dir / "consumer-manifest.json").read_bytes())
        require(manifest["schema"] == "jain-b80f-owned-consumer-manifest/v1"
                and manifest["consumer"] == expected_consumer
                and manifest["producer_run_id"] == PRODUCER_RUN
                and manifest["producer_attempt"] == 1
                and manifest["producer_integration_commit"] == PRODUCER
                and manifest["receiver_sha256"] == CONTROL["receive-hosted-checkpoint.py"]
                and manifest["transport_helper_sha256"] == CONTROL["hosted-log-transport.py"]
                and manifest["proof_acceptance"] == "independent-review-required",
                "Consumer manifest provenance differs")
        require(set(actual) == set(manifest["files"]) | {"consumer-manifest.json"},
                "Complete owned tar inventory differs")
        for name, row in manifest["files"].items():
            require(actual[name] == row, "Owned file body differs from original manifest")
        report = decode((records_dir / "receiver-report.json").read_bytes())
        require(report["transport_status"] == "verified-complete-archive"
                and report["proof_acceptance"] == "not-performed-independent-review-required"
                and report["mode"] == "final" and report["run_id"] == PRODUCER_RUN
                and report["integration_commit"] == report["head_sha"] == PRODUCER
                and report["receiver_sha256"] == CONTROL["receive-hosted-checkpoint.py"]
                and report["complete_owned_root_count"] == report["exported_owned_log_count"] == 11
                and report["exported_owned_facet_count"] == 66
                and report["reported_complete_fresh_pass"] is True,
                "Original verified-receiver result differs")
        require(set(report["exported_files"]) == set(manifest["files"]) - {"receiver-report.json"},
                "Receiver/consumer inventories differ")
        for name, row in report["exported_files"].items():
            require(actual[name] == row, "Receiver export body differs")
        pins_raw = (records_dir / "expected-pins.json").read_bytes()
        require(sha(pins_raw) == PINS_SHA, "Original approved pin bytes differ")
        pins = decode(pins_raw)
        producer_run_raw = (records_dir / "provider/run.json").read_bytes()
        producer_artifact_raw = (records_dir / "provider/artifact.json").read_bytes()
        marker = decode((records_dir / "checkpoint.json").read_bytes())
        spec = importlib.util.spec_from_file_location("reviewed_b80f_receiver",
                                    transport_dir / "receive-hosted-checkpoint.py")
        core = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(core)  # Exact independently reviewed source digest checked above.
        producer = core.validate_pins(pins, producer_artifact_raw, decode(producer_artifact_raw),
                                      producer_run_raw, decode(producer_run_raw), "final")
        require(marker["producer"] == producer and marker["source_commit"] == PRODUCER
                and marker["identity"] == pins["identity"]
                and marker["acceptance"] == "cache-and-progress-only",
                "Original checkpoint marker differs")
        prefixes = [name[:-len("/plan.json")] for name in actual
                    if name.startswith("runs/") and name.endswith("/plan.json")]
        require(len(prefixes) == 1, "Original run prefix is not unique")
        prefix = prefixes[0]
        reported = core.report_checks(records_dir, prefix, marker, pins, "final")
        require(reported["reported_complete_fresh_pass"], "Original full fresh report is incomplete")
        for name, row in actual.items():
            if name.startswith(prefix + "/"):
                require(marker["files_sha256"].get(name) == row["sha256"],
                        "Original run file differs from complete checkpoint inventory")
        require(report["verified_tar_member_count"] == len(marker["files_sha256"]) + 1,
                "Original checkpoint inventory count differs")
        for row in transport["text_files"]:
            require(actual[row["path"]] == {"bytes": row["bytes"], "sha256": row["sha256"]},
                    "Complete original text evidence differs")
        results = decode((records_dir / prefix / "strict-results.json").read_bytes())
        inherited = decode((records_dir / prefix / "strict-inherited.json").read_bytes())
        require(isinstance(inherited["borrowed"], dict) and inherited["borrowed"],
                "Original broader project inventory is absent or empty")
        require(all(isinstance(row.get("imports_sha256"), dict) and row["imports_sha256"]
                    for row in results["records"]), "Original direct import map is absent or empty")
        exclusions = []
        for module in EXCLUDED:
            direct = [{"root": row["module"], "path": path}
                      for row in results["records"] for path in row.get("imports_sha256", {})
                      if matches_module(path, module)]
            borrowed = [path for path, info in inherited["borrowed"].items()
                        if matches_module(path, module) or matches_module(info["source"], module)]
            exclusions.append({"module": module, "direct_import_hits": direct,
                               "broader_project_namespace_hits": borrowed})
        inspection = {
            "schema": "jain-b80f-compact-reception-inspection/v1",
            "consumer_run": CONSUMER_RUN, "consumer_commit": CONSUMER,
            "producer_run": PRODUCER_RUN, "genuine_compiled_commit": PRODUCER,
            "compact_artifact_id": artifact["id"], "compact_zip_bytes": zip_path.stat().st_size,
            "compact_zip_sha256": artifact["digest"][7:],
            "archive_bytes": transport["archive_bytes"], "archive_sha256": transport["archive_sha256"],
            "actual_retained_member_count": len(actual), "actual_retained_files": actual,
            "original_run_prefix": prefix, "original_full_fresh_report": reported,
            "direct_import_fingerprint_scope": "Original lean --deps header imports plus companions; not a transitive closure.",
            "broader_project_namespace_scope": "Complete original materialized project namespace; may contain unused modules; excludes package/runtime inventory.",
            "borrowed_entry_count": len(inherited["borrowed"]),
            "additional_main_modules": exclusions,
            "owned_staging_bytes_accounted": total,
            "proof_acceptance": "not-performed-independent-mathematical-and-integration-review-required",
            "unchanged_original_receipts": True,
            "transport_frames": "Not received or reconstructed; this verifies the original compact artifact route.",
        }
        inspection_bytes = (json.dumps(inspection, indent=2, sort_keys=True) + "\n").encode()
        require(len(inspection_bytes) + len(metadata_raw) < 2 * MIB, "Inspection report exceeds reserve")
        (stage / "inspection.json").write_bytes(inspection_bytes)
        (stage / "consumer-provider-metadata.json").write_bytes(metadata_raw)
        require(not os.path.lexists(output), "Output appeared during verification")
        core.commit_no_replace(stage, output)  # Reuse the reviewed atomic no-replace primitive.
        published = True
        return {"output": str(output), "inspection": str(output / "inspection.json"),
                "original_audit": str(output / "original" / prefix / "logs" /
                    "JainFirst.Unconditional.RelativeHomotopyChartCover.Audit.log"),
                "original_receipts": str(output / "original" / prefix),
                "archive": str(output / "transport" / "owned-evidence.tar.gz"),
                "archive_bytes": transport["archive_bytes"],
                "archive_sha256": transport["archive_sha256"],
                "retained_members": len(actual), "accounted_bytes": total,
                "excluded_from_both_original_maps":
                    [row["module"] for row in exclusions if not row["direct_import_hits"]
                     and not row["broader_project_namespace_hits"]],
                "proof_acceptance": inspection["proof_acceptance"]}
    finally:
        if not published and stage.exists():
            shutil.rmtree(stage)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zip", type=Path, required=True)
    parser.add_argument("--consumer-metadata", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(inspect(args.zip, args.consumer_metadata, args.out), indent=2, sort_keys=True))
