#!/usr/bin/env python3
"""Run one isolated, non-acceptance Lean diagnostic with immutable imports."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import time

p = argparse.ArgumentParser()
p.add_argument("--overlay", action="append", required=True)
p.add_argument("--input", required=True)
p.add_argument("--name", required=True)
p.add_argument("--seconds", type=int, default=180)
p.add_argument("--memory-mib", type=int, default=4000)
a = p.parse_args()
if not a.name.replace("-", "").replace("_", "").isalnum():
    raise SystemExit("Unsafe diagnostic name")

base = Path(__file__).parent
lean = Path("/workspace/library-files/jain-6e96-recovery/runtime/lean-4.36.0-linux/bin/lean")
expected_compiler = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
compiler_sha = hashlib.sha256(lean.read_bytes()).hexdigest()
assert compiler_sha == expected_compiler
source = Path(a.input).read_bytes()
assert b"set_option maxHeartbeats 17000000" in source
assert b"set_option synthInstance.maxHeartbeats 240000" in source
work = base / "runs" / a.name
work.mkdir(parents=True, exist_ok=False)
module = work / "JainFirst/Unconditional/RelativeContinuationFredholm/MovingProduction.lean"
module.parent.mkdir(parents=True)
module.write_bytes(source)

cache = Path("/workspace/library-files/jain-6e96-recovery/repo/.lake")
paths = [str(Path(x).resolve()) for x in a.overlay]
assert all(Path(x).is_dir() for x in paths)
paths.extend(str(x / ".lake/build/lib/lean") for x in sorted((cache / "packages").iterdir())
             if (x / ".lake/build/lib/lean").is_dir())
paths.append(str(cache / "build/lib/lean"))
env = dict(os.environ, LEAN_PATH=":".join(paths))
command = [str(lean), "-j1", "-M" + str(a.memory_mib),
           "-DwarningAsError=true", str(module.relative_to(work))]
log = work / "compiler.log"
started = datetime.datetime.now(datetime.timezone.utc).isoformat()
t0 = time.monotonic()
timed_out = False
sentinel_first_seen = {}
max_rss_kib = 0
last_process_status = None
with log.open("wb") as output:
    process = subprocess.Popen(command, cwd=work, env=env, stdout=output,
                               stderr=subprocess.STDOUT, start_new_session=True)
    while True:
        elapsed = time.monotonic() - t0
        for marker in work.glob("PRODUCTION_*.sentinel"):
            if marker.name not in sentinel_first_seen:
                sentinel_first_seen[marker.name] = elapsed
        try:
            status = Path(f"/proc/{process.pid}/status").read_text().splitlines()
            values = dict(line.split(":", 1) for line in status if ":" in line)
            rss = int(values.get("VmRSS", "0 kB").split()[0])
            max_rss_kib = max(max_rss_kib, rss)
            last_process_status = {key: values.get(key, "").strip()
                                   for key in ("Name", "State", "VmRSS", "VmPeak", "VmSize")}
        except (OSError, ValueError):
            pass
        if elapsed >= a.seconds:
            timed_out = True
            os.killpg(process.pid, signal.SIGTERM)
            try:
                code = process.wait(timeout=15)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                code = process.wait()
            break
        try:
            code = process.wait(timeout=min(1, a.seconds - elapsed))
            break
        except subprocess.TimeoutExpired:
            pass
sentinels = {}
for marker in sorted(work.glob("PRODUCTION_*.sentinel")):
    data = marker.read_bytes()
    sentinels[marker.name] = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
                             "text": data.decode("utf-8"),
                             "first_observed_seconds": sentinel_first_seen.get(marker.name)}
raw_log = log.read_bytes()
compiled_suffixes = (".olean", ".olean.server", ".olean.private", ".ilean", ".ir", ".ir.sig")
compiled_outputs = sorted(str(path.relative_to(work)) for path in work.rglob("*")
                          if path.is_file() and path.name.endswith(compiled_suffixes))
receipt = {
    "acceptance": "none; supplementary single-module diagnostic only",
    "source_sha256": hashlib.sha256(source).hexdigest(),
    "compiler_sha256": compiler_sha,
    "command": command,
    "lean_path": paths,
    "started_at": started,
    "finished_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "elapsed_seconds": time.monotonic() - t0,
    "wall_timeout_seconds": a.seconds,
    "timed_out": timed_out,
    "exit_code": code,
    "imports_ready_seen": "PRODUCTION_IMPORTS_READY.sentinel" in sentinels,
    "context_ready_seen": "PRODUCTION_CONTEXT_READY.sentinel" in sentinels,
    "header_marker_seen": "PRODUCTION_HEADER_ELABORATED.sentinel" in sentinels,
    "sentinels": sentinels,
    "max_rss_kib": max_rss_kib,
    "last_process_status": last_process_status,
    "log_bytes": len(raw_log),
    "log_sha256": hashlib.sha256(raw_log).hexdigest(),
    "emitted_compiled_outputs": bool(compiled_outputs),
    "compiled_output_paths": compiled_outputs,
}
(work / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2), flush=True)
