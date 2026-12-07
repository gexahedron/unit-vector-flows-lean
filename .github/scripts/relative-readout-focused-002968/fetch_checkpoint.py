"""Authenticate and safely extract the one immutable inherited proof checkpoint."""

import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import tarfile
import time
import zipfile

from ci_common import BASE, BUILD, METADATA, CHECKPOINT, SPEC, guard, require, sha, write_json


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", "repos/gexahedron/unit-vector-flows-lean/" + path], text=True))


def safe_relative(name):
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and str(p) == name, "Unsafe checkpoint path: " + name)
    return p


def main():
    guard()
    pin = SPEC["checkpoint"]
    require(not METADATA.exists(), "Refusing existing checkpoint metadata destination")
    METADATA.mkdir()
    provider = api(f"actions/artifacts/{pin['artifact_id']}")
    run = api(f"actions/runs/{pin['run_id']}")
    require(provider["id"] == pin["artifact_id"] and not provider["expired"]
            and provider["size_in_bytes"] == pin["archive_bytes"]
            and provider["digest"] == "sha256:" + pin["archive_sha256"]
            and provider["workflow_run"]["id"] == pin["run_id"]
            and provider["workflow_run"]["head_sha"] == pin["head_sha"], "Original checkpoint provider mismatch")
    require(run["id"] == pin["run_id"] and run["head_sha"] == pin["head_sha"]
            and run["status"] == "completed" and run["conclusion"] == pin["run_conclusion"]
            and pin["run_conclusion"] in {"success", "failure", "cancelled", "timed_out"},
            "Checkpoint producer conclusion differs from its explicit immutable pin")
    write_json(METADATA / "provider.json", provider)
    write_json(METADATA / "provider-run.json", run)
    archive = BASE / "original-checkpoint.zip"
    # Retry only transport failures of the identical immutable artifact GET.
    # A successful GET still faces every original size/digest/member check below.
    partial = archive.with_suffix('.partial')
    require(not archive.exists() and not partial.exists(), 'Refusing existing download paths')
    attempts = []
    for attempt in range(1, 5):
        timed_out = False
        with partial.open('wb') as output:
            try:
                result = subprocess.run(
                    ['gh', 'api', f"repos/gexahedron/unit-vector-flows-lean/actions/artifacts/{pin['artifact_id']}/zip"],
                    stdout=output, stderr=subprocess.PIPE, timeout=300, check=False)
                code, diagnostic = result.returncode, result.stderr
            except subprocess.TimeoutExpired as error:
                timed_out = True
                code, diagnostic = 124, error.stderr or b'Artifact GET timed out after 300 seconds'
        log = METADATA / ('download-attempt-' + str(attempt) + '.log')
        log.write_bytes(diagnostic)
        attempts.append({'attempt': attempt, 'exit_code': code, 'received_bytes': partial.stat().st_size,
                         'stderr_sha256': sha(log), 'timeout_seconds': 300})
        write_json(METADATA / 'download-attempts.json', attempts)
        if code == 0:
            partial.rename(archive)
            break
        error = diagnostic.decode('utf-8', errors='replace')
        status = re.search(r'HTTP (\d{3})\b', error)
        retryable = timed_out or (status is not None and
                    (status.group(1) in {'408', '429'} or status.group(1).startswith('5')))
        retryable = retryable or (status is None and bool(re.search(
            r'EOF|connection reset|TLS handshake timeout|i/o timeout|context deadline exceeded',
            error, flags=re.IGNORECASE)))
        reason = '300 second timeout' if timed_out else ('HTTP ' + status.group(1) if status else 'transport failure')
        partial.unlink()
        require(retryable and attempt < 4,
                'Original checkpoint artifact GET failed on attempt ' + str(attempt) + ': ' + reason)
        print('Retrying original checkpoint download after ' + reason
              + '; completed attempt ' + str(attempt), flush=True)
        time.sleep(2 ** attempt)
    require(archive.stat().st_size == pin["archive_bytes"] and sha(archive) == pin["archive_sha256"],
            "Original checkpoint ZIP bytes differ")
    names = {"archive.json", "inventory.json", "project-checkpoint.tar.gz"}
    with zipfile.ZipFile(archive) as source:
        members = source.infolist()
        require(len(members) == len(names) and {m.filename for m in members} == names,
                "Unexpected checkpoint ZIP members")
        for member in members:
            safe_relative(member.filename)
            require(not member.is_dir() and not stat.S_ISLNK(member.external_attr >> 16), "Unsafe ZIP member type")
            with source.open(member) as reader, (METADATA / member.filename).open("xb") as output:
                shutil.copyfileobj(reader, output, length=1024 * 1024)
    require(sha(METADATA / "inventory.json") == pin["inventory_sha256"], "Checkpoint inventory digest differs")
    inventory = json.loads((METADATA / "inventory.json").read_text())
    tarpath = METADATA / "project-checkpoint.tar.gz"
    require(tarpath.stat().st_size == pin["tar_bytes"] and sha(tarpath) == pin["tar_sha256"], "Checkpoint tar bytes differ")
    recorded = json.loads((METADATA / "archive.json").read_text())
    require(recorded["archive_sha256"] == pin["tar_sha256"] and recorded["archive_bytes"] == pin["tar_bytes"]
            and recorded["inventory_sha256"] == pin["inventory_sha256"]
            and recorded["files"] == pin["file_count"] and recorded["modules"] == pin["module_count"],
            "Checkpoint archive metadata differs")
    require(len(inventory["files"]) == pin["file_count"] and len(inventory["accepted_modules"]) == pin["module_count"],
            "Checkpoint inventory counts differ")
    seen, total, metadata_seen = set(), 0, False
    with tarfile.open(tarpath, mode="r|gz") as source:
        for member in source:
            rel = safe_relative(member.name)
            if member.name == "inventory.json":
                require(member.isfile() and not metadata_seen and seen == set(inventory["files"])
                        and member.size == (METADATA / "inventory.json").stat().st_size,
                        "Unexpected appended checkpoint inventory member")
                digest = hashlib.sha256()
                with source.extractfile(member) as reader:
                    for block in iter(lambda: reader.read(1024 * 1024), b""):
                        digest.update(block)
                require(digest.hexdigest() == pin["inventory_sha256"],
                        "Appended inventory differs from the authenticated outer inventory")
                metadata_seen = True
                continue
            require(member.isfile() and member.name not in seen and member.name in inventory["files"],
                    "Unsafe, duplicate or unlisted checkpoint tar member")
            entry = inventory["files"][member.name]
            require(member.size == entry["bytes"], "Checkpoint tar member size differs")
            target = CHECKPOINT / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            require(target.resolve().is_relative_to(CHECKPOINT), "Checkpoint path escaped extraction root")
            with source.extractfile(member) as reader, target.open("xb") as output:
                shutil.copyfileobj(reader, output, length=1024 * 1024)
            require(sha(target) == entry["sha256"], "Checkpoint member bytes differ: " + member.name)
            seen.add(member.name)
            total += member.size
    require(seen == set(inventory["files"]) and total == pin["uncompressed_bytes"] and metadata_seen,
            "Incomplete checkpoint extraction or missing authenticated final inventory")
    write_json(BUILD / "checkpoint-adoption.json", {
        "schema": "jain-relative-homotopy-checkpoint-transport/v1", "provider": provider,
        "archive_sha256": pin["archive_sha256"], "inventory_sha256": pin["inventory_sha256"],
        "tar_sha256": pin["tar_sha256"], "files_verified": len(seen), "uncompressed_bytes": total,
        "appended_inventory_sha256": pin["inventory_sha256"], "total_regular_members": len(seen) + 1,
        "scope": "Authenticated transport only. The strict source-replay consumer must still validate every adopted receipt, log, source/import closure and all six outputs."})
    require(json.loads((BUILD / "ci-cache-pin.json").read_text()) == SPEC["restore_marker"], "Inherited producer marker differs")
    archive.unlink()
    tarpath.unlink()
    guard()


if __name__ == "__main__":
    main()
