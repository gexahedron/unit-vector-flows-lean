"""Transport exact existing checkpoint bytes; this grants no proof acceptance."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import stat
import subprocess
import tarfile
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "refs/heads/codex/c1c23a72-checkpoint-transport-20261207"
ARTIFACT = 16033811913
RUN = 47757818714
HEAD = "d1b649d97af73acdf829a05e6193897fd5161c92"
ZIP_SHA = "a3c17da7a215207d62529aeceda3e0e35511c662082586357e6ffe5be7a129b2"
ZIP_BYTES = 983636926
TAR_SHA = "15a9a0a9718577a03fd8ee746f1e1753931093597c305683451efd0200b8f4e1"
TAR_BYTES = 954917806
INVENTORY_SHA = "63b9331a7f588e2c388f8f59829b883c8d77ef0d284cab1b43ec21b46b1711f4"
COMPILER_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
PARTS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
SCOPE = ("Authenticated transport of existing successful producer bytes only. "
         "Current source, configuration, import-closure and output validation remains mandatory. "
         "No local proof-kernel replay or blueprint acceptance is asserted.")


def require(value, message):
    if not value:
        raise RuntimeError(message)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def api(path):
    return json.loads(subprocess.check_output(
        ["gh", "api", "repos/" + REPOSITORY + "/" + path], text=True))


class HashingReader:
    def __init__(self, stream):
        self.stream = stream
        self.digest = hashlib.sha256()
        self.size = 0

    def read(self, size=-1):
        data = self.stream.read(size)
        self.digest.update(data)
        self.size += len(data)
        return data


def main():
    require(os.environ["GITHUB_REPOSITORY"] == REPOSITORY
            and os.environ["GITHUB_REF"] == BRANCH
            and os.environ["GITHUB_EVENT_NAME"] == "push", "Unexpected helper invocation")
    scripts = Path(__file__).parent
    request_path = scripts / "request.json"
    request = json.loads(request_path.read_text())
    modules = request["modules"]
    require(modules == sorted(set(modules)) and len(modules) == 179
            and all(m.startswith("JainFirst.") for m in modules), "Unexpected module request")
    require(request["producer_inventory_sha256"] == INVENTORY_SHA, "Unpinned request")
    work = Path(os.environ["RUNNER_TEMP"]) / "c1c23a72-checkpoint-transport"
    require(not work.exists(), "Refuse existing transport workspace")
    work.mkdir()
    out = Path("transport-artifact")
    require(not out.exists(), "Refuse existing export")
    out.mkdir()
    provider = api(f"actions/artifacts/{ARTIFACT}")
    run = api(f"actions/runs/{RUN}")
    require(provider["id"] == ARTIFACT and not provider["expired"]
            and provider["size_in_bytes"] == ZIP_BYTES
            and provider["digest"] == "sha256:" + ZIP_SHA
            and provider["workflow_run"]["id"] == RUN
            and provider["workflow_run"]["head_sha"] == HEAD, "Provider identity mismatch")
    require(run["id"] == RUN and run["head_sha"] == HEAD
            and run["status"] == "completed" and run["conclusion"] == "success",
            "Expected successful producer identity mismatch")
    write_json(out / "producer-provider.json", provider)
    write_json(out / "producer-run.json", run)
    archive = work / "checkpoint.zip"
    with archive.open("xb") as stream:
        subprocess.run(["gh", "api", f"repos/{REPOSITORY}/actions/artifacts/{ARTIFACT}/zip"],
                       stdout=stream, check=True)
    require(archive.stat().st_size == ZIP_BYTES and digest(archive) == ZIP_SHA,
            "Original checkpoint ZIP digest mismatch")
    selected = work / "selected"
    selected.mkdir()
    with zipfile.ZipFile(archive) as source:
        entries = source.infolist()
        require(len(entries) == 3 and {m.filename for m in entries}
                == {"archive.json", "inventory.json", "project-checkpoint.tar.gz"},
                "Unexpected original ZIP members")
        require(all(not m.is_dir() and not stat.S_ISLNK(m.external_attr >> 16) for m in entries),
                "Unexpected original ZIP file types")
        inventory_bytes = source.read("inventory.json")
        require(hashlib.sha256(inventory_bytes).hexdigest() == INVENTORY_SHA,
                "Original producer inventory digest mismatch")
        inventory = json.loads(inventory_bytes)
        require(len(inventory["files"]) == 25487 and len(inventory["accepted_modules"]) == 3070,
                "Original producer inventory counts mismatch")
        (out / "producer-inventory.json").write_bytes(inventory_bytes)
        (out / "producer-archive.json").write_bytes(source.read("archive.json"))
        wanted = set()
        for module in modules:
            require(module in inventory["accepted_modules"], "Unaccepted producer module: " + module)
            wanted.add(f"build/receipts/{module}.json")
            wanted.add(f"build/logs/{module}.log")
            for suffix in PARTS:
                wanted.add("unit-vector-flows-lean/.lake/build/lib/lean/"
                           + module.replace(".", "/") + suffix)
        require(wanted <= set(inventory["files"]), "Incomplete producer export membership")
        require(sum(inventory["files"][p]["bytes"] for p in wanted) < 400_000_000,
                "Selected uncompressed payload exceeds bound")
        seen, total, appended = set(), 0, False
        with source.open("project-checkpoint.tar.gz") as compressed:
            reader = HashingReader(compressed)
            with tarfile.open(fileobj=reader, mode="r|gz") as tar:
                for member in tar:
                    p = PurePosixPath(member.name)
                    require(member.isfile() and not p.is_absolute() and ".." not in p.parts
                            and str(p) == member.name, "Unsafe tar member")
                    if member.name == "inventory.json":
                        require(not appended and seen == set(inventory["files"])
                                and member.size == len(inventory_bytes), "Unexpected appended inventory")
                        require(tar.extractfile(member).read() == inventory_bytes,
                                "Appended inventory mismatch")
                        appended = True
                        continue
                    require(member.name not in seen and member.name in inventory["files"],
                            "Duplicate or unlisted tar member")
                    expected = inventory["files"][member.name]
                    require(member.size == expected["bytes"], "Tar member size mismatch")
                    h = hashlib.sha256()
                    target = None
                    if member.name in wanted:
                        path = selected.joinpath(*p.parts)
                        path.parent.mkdir(parents=True, exist_ok=True)
                        target = path.open("xb")
                    with tar.extractfile(member) as original:
                        for block in iter(lambda: original.read(1024 * 1024), b""):
                            h.update(block)
                            if target:
                                target.write(block)
                    if target:
                        target.close()
                    require(h.hexdigest() == expected["sha256"], "Tar member digest mismatch")
                    seen.add(member.name)
                    total += member.size
            for _ in iter(lambda: reader.read(1024 * 1024), b""):
                pass
            require(reader.size == TAR_BYTES and reader.digest.hexdigest() == TAR_SHA,
                    "Original compressed tar digest mismatch")
        require(appended and seen == set(inventory["files"]) and total == 2967191524,
                "Original checkpoint verification was incomplete")
    for module in modules:
        receipt = json.loads((selected / f"build/receipts/{module}.json").read_text())
        require(receipt["module"] == module and receipt["exit_code"] == 0
                and receipt["stable"] is True and receipt["all_six_artifacts"] is True
                and receipt["source_and_imports_before"] == receipt["source_and_imports_after"]
                and receipt["compilerDistribution"]["lean_binary_sha256"] == COMPILER_SHA,
                "Producer receipt is not a stable successful exact-compiler record")
        require(digest(selected / f"build/logs/{module}.log") == receipt["log_sha256"],
                "Producer compiler log mismatch")
    payload = out / "project-supplement.tar.gz"
    with tarfile.open(payload, "w:gz", compresslevel=3, format=tarfile.GNU_FORMAT) as tar:
        for name in sorted(wanted):
            path = selected / name
            require(path.stat().st_size == inventory["files"][name]["bytes"]
                    and digest(path) == inventory["files"][name]["sha256"],
                    "Selected file changed before export")
            info = tar.gettarinfo(str(path), arcname=name)
            info.uid = info.gid = info.mtime = 0
            info.uname = info.gname = ""
            info.mode = 0o644
            with path.open("rb") as stream:
                tar.addfile(info, stream)
    shutil.copyfile(request_path, out / "request.json")
    manifest = {
        "schema": "jain-c1c23a72-checkpoint-supplement/v1", "scope": SCOPE,
        "helper_head": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
        "producer_artifact_id": ARTIFACT, "producer_run_id": RUN,
        "producer_archive_sha256": ZIP_SHA, "producer_tar_sha256": TAR_SHA,
        "producer_inventory_sha256": INVENTORY_SHA, "compiler_sha256": COMPILER_SHA,
        "modules": modules, "files": {p: inventory["files"][p] for p in sorted(wanted)},
        "file_count": len(wanted), "uncompressed_bytes": sum(inventory["files"][p]["bytes"] for p in wanted),
        "archive_name": payload.name, "archive_bytes": payload.stat().st_size,
        "archive_sha256": digest(payload), "request_sha256": digest(request_path),
        "original_files_verified": len(seen), "original_uncompressed_bytes": total,
    }
    write_json(out / "inventory.json", manifest)
    require(sum(p.stat().st_size for p in out.iterdir()) < 490_000_000,
            "Artifact upload exceeds bounded transport size")
    print(json.dumps({"exported_modules": len(modules), "files": len(wanted),
                      "archive_bytes": payload.stat().st_size,
                      "inventory_sha256": digest(out / "inventory.json"), "scope": SCOPE}))


if __name__ == "__main__":
    main()
