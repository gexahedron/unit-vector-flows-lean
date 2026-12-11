#!/usr/bin/env python3
"""Restore a bounded original historical cache; this script never compiles or admits it."""
from pathlib import Path
import hashlib, json, re, shutil, subprocess, tarfile, urllib.request, zipfile

BASE = Path(__file__).resolve().parent
REPO = Path("/home/agent/jain-0b33")
OLD = Path("/workspace/scratch/c70ead4e90cf/lean-build")
ZIP_SHA = "190c9110ada76e7eb65814b6071170aa9acea31cfe1240bcca93e360d14fc0e8"
INNER_SHA = "eab7d7cfbd5ee00167f12ae1adc256fec72d45fade52610d93d97c5467399fef"
INV_SHA = "5ffa099b0ec8fcd1d49b7b8261f3cd7668c6a1ace2670dfb6b89f4378b4ff216"
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")

def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def write(name, value):
    (BASE / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

transport = json.loads((OLD / "actual-sewing-transport-check.json").read_text())
rows = json.loads((BASE / "downloads.json").read_text())
require(len(rows) == len(transport["parts"]) == 4, "Wrong original part count")
require(shutil.disk_usage(BASE).free > 5 * 1024**3, "Insufficient isolated disk reserve")
source_commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=REPO, text=True).strip()
config_sha = {n: sha(REPO / n) for n in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}
manifest = json.loads((REPO / "ci/lean/contributions/continuation-physical-phase-20261209-0b33.json").read_text())
targets = sorted(set(manifest["roots"] + manifest["audits"]))
pending, modules = targets.copy(), set()
sources = {}
while pending:
    module = pending.pop()
    if not module.startswith("JainFirst.") or module in modules:
        continue
    modules.add(module)
    path = REPO / (module.replace(".", "/") + ".lean")
    require(path.is_file(), "Requested source missing: " + module)
    sources[module] = sha(path)
    pending += re.findall(r"(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)", path.read_text())
write("requested-source-cone.json", {
    "source_commit": source_commit, "configuration_sha256": config_sha,
    "targets": targets, "source_sha256": sources,
    "acceptance": "selection-only-no-input-qualification-or-mathematical-acceptance"
})
archive_path = BASE / "original-project-checkpoint.zip"
whole = hashlib.sha256()
downloaded = []
with archive_path.open("xb") as output:
    for row, expected in zip(rows, transport["parts"]):
        number = int(re.search(r"-part-(\d+)-", row["name"])[1])
        require(expected["name"] == f"part-{number:02}.bin", "Part ordering differs")
        temporary = BASE / f"part-{number:02}.zip"
        request = urllib.request.Request(row["download_url"])
        h, count = hashlib.sha256(), 0
        with urllib.request.urlopen(request, timeout=30) as response, temporary.open("xb") as f:
            while chunk := response.read(1024 * 1024):
                h.update(chunk)
                count += len(chunk)
                f.write(chunk)
        require(count == row["zip_bytes"] and h.hexdigest() == row["zip_sha256"],
                "Downloaded original ZIP part differs")
        inner, inner_bytes = hashlib.sha256(), 0
        with zipfile.ZipFile(temporary) as part:
            require(part.namelist() == [expected["name"]], "Unexpected part members")
            with part.open(expected["name"]) as f:
                while chunk := f.read(1024 * 1024):
                    inner.update(chunk)
                    whole.update(chunk)
                    inner_bytes += len(chunk)
                    output.write(chunk)
        require(inner_bytes == expected["bytes"] and inner.hexdigest() == expected["sha256"],
                "Original part body differs")
        downloaded.append({k: v for k, v in row.items() if k != "download_url"} |
                          {"inner_bytes": inner_bytes, "inner_sha256": inner.hexdigest()})
        temporary.unlink()
        write("verified-parts.json", downloaded)
        print("Verified original part", number, inner_bytes, flush=True)
require(archive_path.stat().st_size == transport["archive_bytes"]
        and whole.hexdigest() == ZIP_SHA, "Original complete ZIP differs")
print("Verified original archive", archive_path.stat().st_size, ZIP_SHA, flush=True)

class DigestReader:
    def __init__(self, stream):
        self.stream, self.digest = stream, hashlib.sha256()
    def read(self, n=-1):
        data = self.stream.read(n)
        self.digest.update(data)
        return data

with zipfile.ZipFile(archive_path) as archive:
    inv_bytes = archive.read("inventory.json")
    require(hashlib.sha256(inv_bytes).hexdigest() == INV_SHA, "Original inventory differs")
    inventory = json.loads(inv_bytes)
    old = json.loads((OLD / "historical-actual-input-qualification.json").read_text())
    present = {row["module"] for row in old["verified"]}
    extra = (modules & set(inventory["accepted_modules"])) - present
    selected = set()
    for module in extra:
        prefix = "unit-vector-flows-lean/.lake/build/lib/lean/" + module.replace(".", "/")
        selected.update(prefix + suffix for suffix in SUFFIXES)
        selected.add(inventory["accepted_modules"][module]["receipt"])
        selected.add("build/logs/" + module + ".log")
    total = sum(inventory["files"][name]["bytes"] for name in selected)
    require(total < 3 * 1024**3, "Selected restoration exceeds its bound")
    require(shutil.disk_usage(BASE).free > total + 1024**3, "Insufficient extraction headroom")
    write("selection.json", {"requested_modules": len(modules), "additional_modules": sorted(extra),
                            "missing_modules": sorted(modules - set(inventory["accepted_modules"])),
                            "selected_files": len(selected), "selected_bytes": total,
                            "free_bytes": shutil.disk_usage(BASE).free})
    print("Selected", len(extra), "original modules,", total, "bytes", flush=True)
    destination = BASE / "restored"
    destination.mkdir()
    seen, seen_all, verified = set(), set(), 0
    with archive.open("project-checkpoint.tar.gz") as inner:
        reader = DigestReader(inner)
        with tarfile.open(fileobj=reader, mode="r|gz") as tar:
            for entry in tar:
                name = entry.name.removeprefix("./")
                path = Path(name)
                require(not path.is_absolute() and ".." not in path.parts, "Unsafe original path")
                if entry.isdir():
                    continue
                require(entry.isfile() and name not in seen_all, "Non-file or duplicate archive member")
                seen_all.add(name)
                expected = inventory["files"].get(name)
                require(expected is not None or name == "inventory.json", "Unlisted archive member")
                output = None
                if name in selected:
                    target = destination / path
                    target.parent.mkdir(parents=True, exist_ok=True)
                    output = target.open("xb")
                h, count = hashlib.sha256(), 0
                try:
                    with tar.extractfile(entry) as stream:
                        while chunk := stream.read(1024 * 1024):
                            h.update(chunk)
                            count += len(chunk)
                            if output:
                                output.write(chunk)
                finally:
                    if output:
                        output.close()
                if name in selected:
                    seen.add(name)
                if expected is not None:
                    require(count == expected["bytes"] and h.hexdigest() == expected["sha256"],
                            "Original file differs: " + name)
                    verified += 1
        while reader.read(1024 * 1024):
            pass
        require(reader.digest.hexdigest() == INNER_SHA, "Original inner archive differs")
    require(seen == selected and verified == 26629, "Incomplete original file verification")
    report = {
        "schema": "phase-0b33-isolated-historical-restoration-v1",
        "source_commit": source_commit, "configuration_sha256": config_sha,
        "producer_run": 47827148250, "transport_run": 47845627778,
        "zip_sha256": ZIP_SHA, "inner_sha256": INNER_SHA, "inventory_sha256": INV_SHA,
        "selected_modules": sorted(extra), "selected_files": len(seen),
        "selected_bytes": total, "verified_original_archive_files": verified,
        "destination": str(destination),
        "namespace": str(destination / "unit-vector-flows-lean/.lake/build/lib/lean"),
        "original_receipts": str(destination / "build/receipts"),
        "stock_outputs_modified": False,
        "status": "extracted-and-original-file-hashes-verified-current-input-qualification-pending",
        "mathematical_acceptance": False,
        "note": "The original source, compiler, config, direct imports and all producer input/output hashes must be qualified against the current source before reuse."
    }
    write("restoration.json", report)
    archive_path.unlink()
    print(json.dumps({k: v for k, v in report.items() if k != "selected_modules"}), flush=True)

