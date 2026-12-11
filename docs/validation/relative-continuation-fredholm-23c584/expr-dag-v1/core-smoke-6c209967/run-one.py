#!/usr/bin/env python3
import hashlib, json, os, pathlib, subprocess, sys, time
root = pathlib.Path(__file__).resolve().parent
compiler = pathlib.Path("/home/agent/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
expected = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
assert hashlib.sha256(compiler.read_bytes()).hexdigest() == expected
label, *arguments = sys.argv[1:]
assert label and "/" not in label
log = root / (label + ".log")
report = root / (label + ".json")
command = [str(compiler), "-DwarningAsError=true", "-j1", "-M4096", *arguments]
env = dict(os.environ)
env["LEAN_PATH"] = str(root)
receipt = {"status": "started", "label": label, "command": command,
           "cwd": str(root), "LEAN_PATH": str(root), "compiler_sha256": expected,
           "wall_limit_seconds": 180, "codec_work_limit": 1000000,
           "project_proof_acceptance": False, "input_files": {}}
for name in ["ExprDagCodec.lean", "ExprDagSmoke.lean", "independent-fixtures.json", "codec-binding.json"]:
    path = root / name
    if path.is_file():
        data = path.read_bytes()
        receipt["input_files"][name] = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
report.write_text(json.dumps(receipt, indent=2) + "\n")
started = time.monotonic()
with log.open("wb") as output:
    try:
        result = subprocess.run(command, cwd=root, env=env, stdout=output,
                                stderr=subprocess.STDOUT, timeout=180)
        receipt["exit_code"] = result.returncode
        receipt["timeout"] = False
    except subprocess.TimeoutExpired:
        receipt["exit_code"] = None
        receipt["timeout"] = True
receipt["seconds"] = time.monotonic() - started
data = log.read_bytes()
receipt["output"] = {"path": str(log), "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
receipt["status"] = "diagnostic-only-passed" if receipt["exit_code"] == 0 else "failed"
report.write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2), flush=True)
if receipt["exit_code"] != 0:
    print(data[:16384].decode("utf-8", "replace"), flush=True)
    sys.exit(1)
