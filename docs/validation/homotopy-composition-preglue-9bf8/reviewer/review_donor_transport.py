#!/usr/bin/env python3
"""Independent review of preserved donor transport; no compiler acceptance."""
import gzip
import hashlib
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
MAIN = Path("/workspace/library-files/jain-b80f-main-cache-transfer")
OLD = Path("/workspace/library-files/jain-6e96-recovery")
checks = []
inputs = {}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read(path):
    path = Path(path)
    data = path.read_bytes()
    inputs[str(path)] = {"bytes": len(data), "sha256": sha(data)}
    return data

def document(path):
    data = read(path)
    return json.loads(gzip.decompress(data) if str(path).endswith(".gz") else data)

def check(name, condition):
    checks.append({"check": name, "pass": bool(condition)})
    if not condition:
        raise AssertionError(name)

provider = document(HERE / "provider-metadata.json")
runs = {r["id"]: r for r in provider["runs"]}
artifacts = {r["id"]: r for r in provider["artifacts"]}
for run_id, head in [(48455606378, "57f24704ded209067fedc2274e8fd002353759b1"),
                     (48169698680, "8dff0128950400292d98f16e584be93e058ac31e")]:
    run = runs[run_id]
    check(f"official main donor run {run_id}",
          all(run[k] == v for k, v in {
              "head_sha": head, "head_branch": "main", "event": "push",
              "status": "completed", "conclusion": "success", "run_attempt": 1,
              "path": ".github/workflows/lean-ci.yml"}.items()))

outer = document(MAIN / "outer-verification.json")
inner = document(MAIN / "inner-verification.json")
main_raw = gzip.decompress(read(MAIN / "original-main-checkpoint-marker.json.gz"))
main = json.loads(main_raw)
main_sha = sha(main_raw)
official_main = artifacts[16359602910]
check("main outer receipt matches official artifact metadata",
      outer["verified"] and outer["zip_bytes"] == official_main["size_in_bytes"]
      and "sha256:" + outer["zip_sha256"] == official_main["digest"])
pack_line = provider["original_main_job"]["checkpoint_receipt_line"]
official_pack = json.loads(pack_line[pack_line.index("{"):])
check("main inner archive receipt matches official hosted pack output",
      inner["checkpoint_sha256"] == official_pack["sha256"]
      and inner["checkpoint_bytes"] == official_pack["bytes"]
      and inner["outer_zip_sha256"] == outer["zip_sha256"]
      and inner["zip_members_exact"] and inner["zip_crc_verified"])
check("main marker producer and inventory",
      main["source_commit"] == runs[48455606378]["head_sha"]
      and main["producer"]["GITHUB_RUN_ID"] == "48455606378"
      and main["producer"]["GITHUB_RUN_ATTEMPT"] == "1"
      and main["producer"]["GITHUB_SHA"] == runs[48455606378]["head_sha"]
      and len(main["files_sha256"]) == official_pack["files"])
compact = document(MAIN / "lossless-json-compaction-receipt.json")
marker_compact = next(r for r in compact["files"]
                      if r["preservedGzip"].endswith("original-main-checkpoint-marker.json.gz"))
check("main marker lossless preservation receipt",
      main_sha == marker_compact["originalSHA256"]
      and len(main_raw) == marker_compact["originalBytes"]
      and inputs[str(MAIN / "original-main-checkpoint-marker.json.gz")]["sha256"]
          == marker_compact["gzipSHA256"] and marker_compact["byteExactRoundtrip"])
main_derivatives = []
for sub, marker_name in [("frontier-supplement", "checkpoint-marker.json"),
                         ("full-supplement", "checkpoint-marker.json.gz")]:
    extraction = document(MAIN / sub / "extraction-receipt.json")
    restore = document(MAIN / sub / "standard-restore-receipt.json")
    marker_bytes = read(MAIN / sub / marker_name)
    if marker_name.endswith(".gz"):
        marker_bytes = gzip.decompress(marker_bytes)
    marker = json.loads(marker_bytes)
    check(f"{sub} original archive and marker binding",
          extraction["source_sha256"] == official_pack["sha256"]
          and extraction["source_bytes"] == official_pack["bytes"]
          and extraction["source_marker_sha256"] == main_sha
          and extraction["source_stable"]
          and extraction["all_original_member_names_matched"])
    check(f"{sub} derivative marker and original member hashes",
          sha(marker_bytes) == extraction["derived_marker_sha256"]
          and all(main["files_sha256"].get(k) == v
                  for k, v in marker["files_sha256"].items()))
    check(f"{sub} standard restore receipt binding",
          restore["exit_code"] == 0
          and restore["archive_sha256"] == extraction["archive_sha256"]
          and restore["derived_marker_sha256"] == extraction["derived_marker_sha256"]
          and restore["selected_files"] == len(marker["files_sha256"])
          and not restore.get("resident_hash_mismatches", [])
          and not restore.get("resident_hash_or_stability_mismatches", []))
    main_derivatives.append({"subset": sub, "files": len(marker["files_sha256"]),
                             "marker_sha256": sha(marker_bytes)})

transport = runs[48454284782]
metadata_zip = OLD / "metadata/identity-cache-aa863-metadata-48454284782-1.zip"
zip_bytes = read(metadata_zip)
official_meta = artifacts[16360431262]
check("transport metadata ZIP directly matches official artifact",
      len(zip_bytes) == official_meta["size_in_bytes"]
      and "sha256:" + sha(zip_bytes) == official_meta["digest"]
      and transport["head_sha"] == "6df26f4ae78a04d2c743aa7f749b2000fa2214be"
      and transport["status"] == "completed" and transport["conclusion"] == "success"
      and transport["run_attempt"] == 1)
with zipfile.ZipFile(metadata_zip) as zipped:
    check("transport metadata ZIP CRC and exact inventory",
          zipped.testzip() is None and set(zipped.namelist()) == {
              "chunks.json", "donor-checkpoint.json", "donor.json",
              "native-probe.log", "selection.json"})
    for name in zipped.namelist():
        check("metadata member " + name,
              zipped.read(name) == read(OLD / "metadata" / name))
donor = document(OLD / "metadata/donor.json")
original_old = document(OLD / "metadata/donor-checkpoint.json")
selection = document(OLD / "metadata/selection.json")
chunks = document(OLD / "metadata/chunks.json")
derived = document(OLD / "metadata/derived-checkpoint-marker.json")
derived_receipt = document(OLD / "derived-checkpoint-receipt.json")
restore_old = document(OLD / "standard-restore-receipt.json")
check("transport donor identity equals official original donor",
      all(runs[48169698680][k] == v for k, v in donor["run"].items())
      and all(artifacts[16223281123][k] == v for k, v in donor["artifact"].items()))
check("transport donor marker digest and identity",
      inputs[str(OLD / "metadata/donor-checkpoint.json")]["sha256"] == donor["marker_sha256"]
      and original_old["source_commit"] == runs[48169698680]["head_sha"])
check("selection preserves original donor member hashes",
      all(original_old["files_sha256"].get(k) == v["sha256"]
          for k, v in selection["files"].items()))
check("derived marker exactly equals complete selection hash inventory",
      derived["files_sha256"] == {k: v["sha256"] for k, v in selection["files"].items()}
      and len(derived["files_sha256"]) == 65464)
check("derivation chains original metadata digests",
      chunks["selection_sha256"] == inputs[str(OLD / "metadata/selection.json")]["sha256"]
      and derived["transport_derivation"]["original_selection_sha256"] == chunks["selection_sha256"]
      and derived["transport_derivation"]["original_chunks_sha256"] ==
          inputs[str(OLD / "metadata/chunks.json")]["sha256"]
      and derived["transport_derivation"]["original_donor"] == donor)
for key, path in [("receiver_sha256", OLD / "receive_part.py"),
                  ("normalizer_sha256", OLD / "normalize_checkpoint.py")]:
    check("derivation script identity " + key,
          sha(read(path)) == derived["transport_derivation"][key])
exporter = read(OLD / "metadata/identity-cache-export-aa863.py")
exporter_blob = hashlib.sha1(b"blob " + str(len(exporter)).encode() + b"\0" + exporter).hexdigest()
check("transport exporter equals exact official helper commit source",
      exporter_blob == provider["official_transport_sources"]["exporter_blob"])
check("derived checkpoint and original standard restore receipts",
      derived_receipt["marker_sha256"] ==
          inputs[str(OLD / "metadata/derived-checkpoint-marker.json")]["sha256"]
      and derived_receipt["transport_derivation"] == derived["transport_derivation"]
      and derived_receipt["native_files"] == len(derived["files_sha256"])
      and derived_receipt["archive_sha256"] == restore_old["archive_sha256"]
      and restore_old["exit_code"] == 0)
check("both donors and derived checkpoint retain identical compiler/configuration",
      main["identity"] == original_old["identity"] == derived["identity"]
      == selection["identity"])

preflight_path = HERE.parent / "tracks-1796896071468698240/preflight.json"
preflight = document(preflight_path)
hashes_main = set(main["files_sha256"].values())
hashes_old = set(original_old["files_sha256"].values())
groups = {"main": [], "older_only": [], "unmatched": []}
for path, row in preflight["borrowed"].items():
    digest = row["sha256"]
    group = "main" if digest in hashes_main else "older_only" if digest in hashes_old else "unmatched"
    groups[group].append(path)
# This is a digest-membership cross-check. Source/recipe/module binding is a separate review.
result = {
    "schema": "homotopy-composition-preglue-independent-donor-review/v1",
    "classification": "DONOR-TRANSPORT-PROVENANCE-REVIEW; not current recipe or proof acceptance",
    "reviewer": "paper_audit",
    "checks": checks,
    "input_files": inputs,
    "main_derivatives": main_derivatives,
    "retained_main_marker_sha256": main_sha,
    "directly_authenticated_transport_metadata_sha256": sha(zip_bytes),
    "tracks_preflight_digest_membership": {
        "main": len(groups["main"]), "older_only": len(groups["older_only"]),
        "unmatched": groups["unmatched"],
        "qualification": "Digest membership only; exact final module/source/recipe binding remains separate."
    },
    "limitations": [
        "Original large main ZIP/checkpoint and derived old transport archive were cleaned. Main linkage uses preserved full-archive extraction/restore receipts, independently matched to live official metadata and hosted pack output; no fresh full archive rehash is claimed.",
        "The old donor metadata ZIP was rehashed directly, CRC checked, and every metadata member compared. Exact exporter source was independently retrieved from its successful hosted commit.",
        "Current source/module/import closure mapping and current standard Lake plus fresh checks remain required.",
    ],
}
(HERE / "donor-transport-review.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
print(json.dumps({"checks_passed": len(checks), "input_files": len(inputs),
                  "main_derivatives": main_derivatives,
                  "tracks_digest_membership": result["tracks_preflight_digest_membership"],
                  "classification": result["classification"]}, indent=2))
