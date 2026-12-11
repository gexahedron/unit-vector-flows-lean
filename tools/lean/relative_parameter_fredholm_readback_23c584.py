#!/usr/bin/env python3
"""Export exact receiver files/ranges to logs; no network, writes, Lean or acceptance."""
import argparse, base64, hashlib, json, re
from pathlib import Path, PurePosixPath
SCHEMA = "relative-fredholm-readback-23c584/v1"
HEX = re.compile(r"[0-9a-f]{64}\Z")
CHUNK, MAX_EXPORT, MAX_FILE = 8192, 4 * 1024**2, 90 * 1024**2
def need(ok, message):
    if not ok:
        raise ValueError(message)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result
def checked_file(root, name):
    need(isinstance(name, str) and name and "\\" not in name, "Unsafe path")
    path = PurePosixPath(name)
    need(not path.is_absolute() and path.as_posix() == name and
         all(p not in ("", ".", "..") for p in name.split("/")), "Unsafe path")
    target = root
    for part in path.parts:
        target /= part
        need(not target.is_symlink(), "Symlink forbidden")
    need(target.is_file(), "Missing regular file")
    return target
def bounded(path, limit):
    need(path.stat().st_size <= limit, "File exceeds bound")
    with path.open("rb") as stream:
        raw = stream.read(limit + 1)
    need(len(raw) <= limit, "File grew beyond bound")
    return raw
def identity(path):
    size, digest = 0, hashlib.sha256()
    with path.open("rb") as stream:
        while part := stream.read(1024**2):
            size += len(part)
            need(size <= MAX_FILE, "File exceeds bound")
            digest.update(part)
    return {"bytes": size, "sha256": digest.hexdigest()}
def emit(tag, value):
    print(tag + " " + json.dumps(value, sort_keys=True, separators=(",", ":")), flush=True)
def run(root, request_path):
    request_raw = bounded(request_path, 2 * 1024**2)
    request = json.loads(request_raw, object_pairs_hook=unique)
    need(set(request) == {"schema", "verification_sha256", "evidence_files_sha256", "max_export_bytes", "files"} and
         request["schema"] == SCHEMA, "Wrong request schema")
    need(root.is_dir() and not root.is_symlink(), "Unsafe evidence root")
    pins = {"verification.json": request["verification_sha256"], "evidence-files.json": request["evidence_files_sha256"]}
    raw = {name: bounded(checked_file(root, name), 1024**2) for name in pins}
    need(all(isinstance(d, str) and HEX.fullmatch(d) and sha(raw[n]) == d for n, d in pins.items()), "Metadata pin mismatch")
    status, index = [json.loads(raw[n], object_pairs_hook=unique) for n in pins]
    need(status.get("status") == "evidence-consistent; independent mathematical review required" and
         all(status.get(k) is True for k in ("evidence_complete", "checkpoint_complete", "provider_authenticated")) and
         status.get("blueprint_status_change") is False and index.get("verification_sha256") == pins["verification.json"], "Incomplete receiver")
    expected = dict(index["complete_retained_files"])
    need(not set(expected) & set(pins), "Conflicting metadata inventory")
    expected.update({n: {"bytes": len(raw[n]), "sha256": pins[n]} for n in pins})
    rows, limit = request["files"], request["max_export_bytes"]
    need(type(limit) is int and 0 < limit <= MAX_EXPORT and isinstance(rows, list) and 0 < len(rows) <= 64, "Export bound")
    seen, total = set(), 0
    for row in rows:
        need(set(row) == {"path", "bytes", "sha256", "start", "end", "whole_file"}, "Unexpected range fields")
        name = row["path"]
        target = checked_file(root, name)
        need(name not in seen and name in expected and expected[name] == {k: row[k] for k in ("bytes", "sha256")}, "File inventory mismatch")
        seen.add(name)
        need(identity(target) == expected[name], "File hash mismatch")
        a, b, size = row["start"], row["end"], row["bytes"]
        need(all(type(v) is int for v in (a, b, size)) and 0 <= a <= b <= size and (a < b or size == 0) and
             type(row["whole_file"]) is bool and row["whole_file"] == (a == 0 and b == size), "Incomplete or invalid range")
        total += b - a
    need(total <= limit, "Export exceeds exact bound")
    manifest = {"schema": SCHEMA, "request_sha256": sha(request_raw), "metadata": pins,
                "files": rows, "export_bytes": total, "mathematical_acceptance": "pending independent review"}
    emit("FREDHOLM_READBACK_BEGIN", manifest)
    chunks = 0
    for row in rows:
        with checked_file(root, row["path"]).open("rb") as stream:
            stream.seek(row["start"])
            offset = row["start"]
            while offset < row["end"]:
                part = stream.read(min(CHUNK, row["end"] - offset))
                need(part, "Unexpected end of file")
                emit("FREDHOLM_READBACK_CHUNK", {"path": row["path"], "offset": offset, "bytes": len(part),
                     "sha256": sha(part), "base64": base64.b64encode(part).decode("ascii")})
                offset += len(part)
                chunks += 1
    need(all(identity(checked_file(root, r["path"])) == expected[r["path"]] for r in rows) and
         all(sha(bounded(checked_file(root, n), 1024**2)) == d for n, d in pins.items()), "Evidence changed during export")
    emit("FREDHOLM_READBACK_END", {**manifest, "chunks": chunks, "transport_complete": True})

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True, type=Path)
    parser.add_argument("--request", required=True, type=Path)
    args = parser.parse_args()
    run(args.root, args.request)
