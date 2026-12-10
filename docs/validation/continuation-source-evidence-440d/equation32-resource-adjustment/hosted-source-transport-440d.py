#!/usr/bin/env python3
"""Read-only producer reception and bounded, lossless job-log transport."""
import argparse
import base64
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

RECEIVER_SHA = "7971f3741dd2a537f6f1d7f30a14baaba00fad812227c1acbf60bf000d9bbb95"
SCOPE_COUNTS = {"equation57": 57, "coherent12": 12}
BUDGET = 2_490_000  # plus small framing; below observed 3,250,278-byte connector result
MAX_PARTS = 32
ARCHIVE_LIMITS = {"equation57": 32 * 1024**2, "coherent12": 16 * 1024**2}
PREFIX = "JAIN440D_"

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def compact(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=True, separators=(",", ":"), allow_nan=False)

def write_json(path, value):
    Path(path).write_text(json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False) + "\n", encoding="utf-8")

def receiver():
    path = Path(__file__).with_name("receive-source-checkpoint-440d.py")
    require(digest(path) == RECEIVER_SHA, "Reviewed receiver bytes differ")
    spec = importlib.util.spec_from_file_location("reviewed_receiver", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def inputs(directory):
    r = receiver()
    directory = Path(directory)
    paths = [directory / n for n in ("pins.json", "artifact-provider.json", "workflow-run.json")]
    values = [r.load_small(p) for p in paths]
    r.validate_pins(values[0][1], *values[1], *values[2], "final")
    return r, paths, values[0][1]

def download(directory, destination):
    _, _, pins = inputs(directory)
    destination = Path(destination)
    size = pins["outer_zip_bytes"]
    require(type(size) is int and 0 < size <= 8 * 1024**3, "Invalid pinned ZIP size")
    require(not destination.exists(), "ZIP destination already exists")
    require(shutil.disk_usage(destination.parent).free >= size + 512 * 1024**2, "Insufficient receiver disk margin")
    endpoint = f"repos/{pins['repository']}/actions/artifacts/{pins['artifact_id']}/zip"
    with destination.open("xb") as stream:
        result = subprocess.run(["gh", "api", "--method", "GET", endpoint], stdout=stream, stderr=subprocess.PIPE)
    if result.returncode:
        destination.unlink(missing_ok=True)
        raise ValueError("Pinned artifact download failed; error body withheld")
    require(destination.stat().st_size == size, "Downloaded ZIP size differs")

def framing(kind, value):
    return PREFIX + kind + " " + compact(value)

def text_lines(root, names):
    for name in names:
        path = root / name
        value = {"path": name, "bytes": path.stat().st_size, "sha256": digest(path)}
        yield framing("TEXT_BEGIN", value)
        count = 0
        with path.open("r", encoding="utf-8", newline="") as stream:
            while text := stream.read(512):
                yield PREFIX + "TEXT " + str(count) + " " + compact(text)
                count += 1
        yield framing("TEXT_END", {**value, "segments": count})

def protocol(root, names, archive, archive_info):
    yield framing("PAYLOAD", {"schema": "jain-440d-lossless-log-payload/v1", **archive_info})
    yield from text_lines(root, names)
    yield framing("ARCHIVE_BEGIN", {**archive_info, "encoding": "base64", "line_characters": 1024})
    count = 0
    with archive.open("rb") as stream:
        while data := stream.read(48 * 1024):
            encoded = base64.b64encode(data).decode("ascii")
            for offset in range(0, len(encoded), 1024):
                yield PREFIX + "B64 " + str(count) + " " + encoded[offset:offset + 1024]
                count += 1
    yield framing("ARCHIVE_END", {**archive_info, "segments": count})

def split_payload(lines, directory, budget=BUDGET):
    parts = []
    total = hashlib.sha256()
    total_bytes = 0
    stream = None
    try:
        for line in lines:
            require(line.startswith(PREFIX) and "\n" not in line and "\r" not in line, "Unsafe protocol line")
            data = (line + "\n").encode("utf-8")
            weight = len(data) + 64  # conservative timestamp/prefix allowance per log line
            require(weight <= budget, "Protocol line exceeds log budget")
            if stream is None or parts[-1]["weighted_log_bytes"] + weight > budget:
                if stream is not None:
                    stream.close()
                    parts[-1]["sha256"] = digest(directory / parts[-1]["path"])
                require(len(parts) < MAX_PARTS, "Actual payload exceeds reviewed split-job bound")
                index = len(parts)
                name = f"part-{index:03d}.txt"
                stream = (directory / name).open("xb")
                parts.append({"index": index, "path": name, "bytes": 0, "lines": 0, "weighted_log_bytes": 0})
            stream.write(data)
            total.update(data)
            total_bytes += len(data)
            parts[-1]["bytes"] += len(data)
            parts[-1]["lines"] += 1
            parts[-1]["weighted_log_bytes"] += weight
        require(parts, "Empty log payload")
        stream.close()
        stream = None
        parts[-1]["sha256"] = digest(directory / parts[-1]["path"])
    finally:
        if stream is not None:
            stream.close()
    return parts, total.hexdigest(), total_bytes

def prepare(directory, zip_path, destination):
    r, paths, pins = inputs(directory)
    scope = r.scope_for(pins)
    count = len(scope["roots"])
    destination = Path(destination)
    verified = destination.with_name(destination.name + "-verified")
    require(not destination.exists() and not verified.exists(), "Reception destination already exists")
    result = r.receive(*paths, verified, local_zip=Path(zip_path), mode="final")
    Path(zip_path).unlink()
    require(result["receiver_sha256"] == RECEIVER_SHA and result["reported_complete_fresh_pass"]
            and result["scope_preset"] == pins["scope_preset"]
            and result["actual_gate_root_count"] == count and result["complete_owned_root_count"] == count
            and result["exported_owned_log_count"] == count and result["exported_owned_facet_count"] == 6 * count,
            "Complete original gate or selected source-only preset output scope differs")
    files = {}
    for path in verified.rglob("*"):
        require(not path.is_symlink(), "Receiver output contains a link")
        if path.is_file():
            files[path.relative_to(verified).as_posix()] = {"bytes": path.stat().st_size, "sha256": digest(path)}
    require(set(files) == set(result["exported_files"]) | {"receiver-report.json"}, "Unexpected receiver output")
    for name, row in result["exported_files"].items():
        require(files[name] == row, "Receiver output changed")
    consumer = {key: os.environ.get(key) for key in ("GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA")}
    manifest = {"schema": "jain-440d-owned-consumer-manifest/v1", "scope_preset": pins["scope_preset"], "files": files, "consumer": consumer,
        "producer_run_id": pins["run_id"], "producer_attempt": pins["run_attempt"],
        "producer_integration_commit": pins["integration_commit"], "actual_gate_roots": result["actual_gate_roots"],
        "exported_owned_roots": result["exported_owned_roots"], "receiver_sha256": RECEIVER_SHA,
        "transport_helper_sha256": digest(__file__), "proof_acceptance": "independent-review-required"}
    write_json(verified / "consumer-manifest.json", manifest)
    destination.mkdir()
    archive = destination / "owned-evidence.tar.gz"
    archive_names = sorted([*files, "consumer-manifest.json"])
    with archive.open("xb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw, compresslevel=9, mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as package:
            for name in archive_names:
                path = verified / name
                info = tarfile.TarInfo(name)
                info.size = path.stat().st_size
                info.mode = 0o644
                info.mtime = 0
                with path.open("rb") as content:
                    package.addfile(info, content)
    archive_bytes = archive.stat().st_size
    archive_limit = ARCHIVE_LIMITS[pins["scope_preset"]]
    print(framing("ARCHIVE_SIZE", {"scope_preset": pins["scope_preset"],
        "archive_bytes": archive_bytes, "archive_limit_bytes": archive_limit}), flush=True)
    require(archive_bytes <= archive_limit, "Actual owned archive exceeds reviewed preset transport bound")
    archive_info = {"archive_bytes": archive_bytes, "archive_sha256": digest(archive)}
    prefixes = [name[:-len("/plan.json")] for name in files if name.startswith("runs/") and name.endswith("/plan.json")]
    require(len(prefixes) == 1, "Unexpected original run prefix")
    prefix = prefixes[0]
    audit = prefix + "/logs/" + scope["audit"] + ".log"
    metadata = ["receiver-report.json", "consumer-manifest.json"] + [
        prefix + "/" + name for name in ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json")
    ] + ["provider/artifact.json", "provider/run.json", "expected-pins.json"]
    other_logs = sorted(name for name in files if name.startswith(prefix + "/logs/") and name != audit)
    text_names = [audit, *metadata, *other_logs]
    require(len(other_logs) == count - 1 and all((verified / name).is_file() for name in text_names), "Required complete text evidence is missing")
    parts, payload_hash, payload_bytes = split_payload(protocol(verified, text_names, archive, archive_info), destination)
    for name, row in files.items():
        require((verified / name).stat().st_size == row["bytes"] and digest(verified / name) == row["sha256"], "Verified evidence changed during packaging")
    report = {"schema": "jain-440d-log-transport/v1", "scope_preset": pins["scope_preset"], "consumer": consumer, **archive_info,
        "payload_sha256": payload_hash, "payload_bytes": payload_bytes, "parts": parts,
        "part_count": len(parts), "text_files": [{"path": name, "bytes": (verified / name).stat().st_size,
            "sha256": digest(verified / name)} for name in text_names],
        "actual_gate_roots": count, "owned_roots": count, "proof_acceptance": "independent-review-required",
        "observed_connector_bytes": 3250278, "body_weight_budget": BUDGET,
        "limit_note": "Empirical successful response, not a documented connector ceiling; all markers and hashes must verify."}
    write_json(destination / "transport.json", report)
    shutil.copyfile(__file__, destination / "hosted-source-transport-440d.py")
    if "GITHUB_OUTPUT" in os.environ:
        with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
            output.write("split=" + ("true" if len(parts) > 1 else "false") + "\n")
            output.write("remaining=" + compact(list(range(1, len(parts))) or [0]) + "\n")
    print(framing("TRANSPORT_READY", {key: report[key] for key in (
        "scope_preset", "archive_sha256", "archive_bytes", "payload_sha256", "payload_bytes", "part_count", "actual_gate_roots", "owned_roots")}))
    return report

def checked_part(directory, index):
    directory = Path(directory)
    report = json.loads((directory / "transport.json").read_text())
    require(report["schema"] == "jain-440d-log-transport/v1" and 0 <= index < report["part_count"] <= MAX_PARTS, "Invalid transport part")
    scope = report.get("scope_preset")
    require(isinstance(scope, str) and scope in SCOPE_COUNTS
            and report["actual_gate_roots"] == SCOPE_COUNTS[scope]
            and report["owned_roots"] == SCOPE_COUNTS[scope], "Unknown/mismatched source-only transport scope")
    part = report["parts"][index]
    require(part["index"] == index and part["path"] == f"part-{index:03d}.txt" and part["weighted_log_bytes"] <= BUDGET, "Part descriptor differs")
    path = directory / part["path"]
    require(not path.is_symlink() and path.stat().st_size <= BUDGET, "Part file exceeds bound or is a link")
    data = path.read_bytes()
    require(len(data) == part["bytes"] and hashlib.sha256(data).hexdigest() == part["sha256"], "Part bytes differ")
    text = data.decode("utf-8")
    require(text.endswith("\n") and all(line.startswith(PREFIX) for line in text.split("\n")[:-1]), "Unsafe or truncated part lines")
    require(len(text.split("\n")) - 1 == part["lines"], "Part line count differs")
    return report, part, data

def emit(directory, index):
    report, part, data = checked_part(directory, index)
    framing_data = {key: report[key] for key in ("scope_preset", "consumer", "archive_sha256", "archive_bytes", "payload_sha256", "payload_bytes", "part_count")}
    framing_data.update(part=part)
    print(framing("EXPORT_BEGIN", framing_data), flush=True)
    import sys
    sys.stdout.buffer.write(data)
    sys.stdout.buffer.flush()
    print(framing("EXPORT_END", framing_data), flush=True)

def selftest(scope_preset):
    count = SCOPE_COUNTS[scope_preset]
    import contextlib
    import io
    value = ('∀ x, 𝒥 x → β.\r\n"quoted" slash\\\tend\n' * 37).encode("utf-8")
    binary = bytes(range(256)) * 257 + b"last!"
    class Capture:
        def __init__(self):
            self.buffer = io.BytesIO()
        def write(self, text):
            self.buffer.write(text.encode("utf-8"))
            return len(text)
        def flush(self):
            self.buffer.flush()
    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary)
        (root / "audit.log").write_bytes(value)
        archive = root / "fixture.bin"
        archive.write_bytes(binary)
        directory = root / "parts"
        directory.mkdir()
        info = {"archive_bytes": len(binary), "archive_sha256": digest(archive)}
        parts, sha, size = split_payload(protocol(root, ["audit.log"], archive, info), directory, budget=8192)
        require(len(parts) > 1 and len(binary) > 48 * 1024, "Cross-boundary fixture was not exercised")
        report = {"schema": "jain-440d-log-transport/v1", "scope_preset": scope_preset,
            "actual_gate_roots": count, "owned_roots": count, "consumer": {"fixture": True},
            **info, "payload_sha256": sha, "payload_bytes": size, "part_count": len(parts), "parts": parts}
        write_json(directory / "transport.json", report)
        recovered = []
        for index, part in enumerate(parts):
            capture = Capture()
            with contextlib.redirect_stdout(capture):
                emit(directory, index)
            lines = capture.buffer.getvalue().decode("utf-8").split("\n")
            require(lines[-1] == "", "Emitted frame lacks final newline")
            begin = json.loads(lines[0].removeprefix(PREFIX + "EXPORT_BEGIN "))
            end = json.loads(lines[-2].removeprefix(PREFIX + "EXPORT_END "))
            body = "".join(line + "\n" for line in lines[1:-2]).encode("utf-8")
            require(begin == end and begin["part"] == part and begin["payload_sha256"] == sha, "Emitted frame descriptors differ")
            require(len(body) == part["bytes"] and hashlib.sha256(body).hexdigest() == part["sha256"], "Emitted part bytes/hash differ")
            recovered.append(body)
        joined = b"".join(recovered)
        require(len(joined) == size and hashlib.sha256(joined).hexdigest() == sha, "Emitted whole-payload binding differs")
        text, encoded, headers = [], [], {}
        for line in joined.decode("utf-8").split("\n")[:-1]:
            if line.startswith(PREFIX + "TEXT "):
                index, item = line[len(PREFIX + "TEXT "):].split(" ", 1)
                require(int(index) == len(text), "Text segment sequence differs")
                text.append(json.loads(item))
            elif line.startswith(PREFIX + "B64 "):
                index, item = line[len(PREFIX + "B64 "):].split(" ", 1)
                require(int(index) == len(encoded), "Binary segment sequence differs")
                encoded.append(item)
            else:
                name, item = line.split(" ", 1)
                require(name not in headers, "Duplicate fixture frame")
                headers[name] = json.loads(item)
        require("".join(text).encode("utf-8") == value, "Unicode/CRLF actual-generator roundtrip failed")
        require(base64.b64decode("".join(encoded), validate=True) == binary, "Cross-read-block binary roundtrip failed")
        for name in ("TEXT_BEGIN", "TEXT_END"):
            header = headers[PREFIX + name]
            require(header["bytes"] == len(value) and header["sha256"] == hashlib.sha256(value).hexdigest(), "Text file hash frame differs")
        for name in ("ARCHIVE_BEGIN", "ARCHIVE_END"):
            require(all(headers[PREFIX + name][key] == val for key, val in info.items()), "Archive hash frame differs")
        require(headers[PREFIX + "TEXT_END"]["segments"] == len(text)
                and headers[PREFIX + "ARCHIVE_END"]["segments"] == len(encoded), "Final segment counts differ")
        with (directory / parts[0]["path"]).open("ab") as altered:
            altered.write(b"x")
        try:
            checked_part(directory, 0)
        except ValueError:
            pass
        else:
            raise ValueError("Changed-part rejection failed")
    print(PREFIX + "SELFTEST " + scope_preset + " passed; actual generator/emitter, Unicode/CRLF, binary read boundary, hashes; no network or Lean")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for command in ("download", "prepare"):
        sub = commands.add_parser(command)
        sub.add_argument("--inputs", required=True, type=Path)
        sub.add_argument("--zip", required=True, type=Path)
        if command == "prepare":
            sub.add_argument("--out", required=True, type=Path)
    sub = commands.add_parser("emit")
    sub.add_argument("--out", required=True, type=Path)
    sub.add_argument("--part", required=True, type=int)
    commands.add_parser("selftest")
    args = parser.parse_args()
    if args.command == "download":
        download(args.inputs, args.zip)
    elif args.command == "prepare":
        prepare(args.inputs, args.zip, args.out)
    elif args.command == "emit":
        emit(args.out, args.part)
    else:
        for scope_preset in SCOPE_COUNTS:
            selftest(scope_preset)

if __name__ == "__main__":
    main()
