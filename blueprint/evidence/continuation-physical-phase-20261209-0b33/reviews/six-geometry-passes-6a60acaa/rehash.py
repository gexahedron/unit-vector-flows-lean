"""Read-only bounded rehash of six exact local geometry receipt dependencies and outputs."""
import hashlib
import json
from pathlib import Path
import sys
import time

expected_path = Path(sys.argv[1])
expected = json.loads(expected_path.read_text())
started = time.time()
checked, issues = [], []
for path, row in expected.items():
    p = Path(path)
    try:
        before = p.stat()
        with p.open("rb") as stream:
            observed = hashlib.file_digest(stream, "sha256").hexdigest()
        after = p.stat()
        stable = (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns) == (
            after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns)
        result = {"path": path, "expected_sha256": row["sha256"],
                  "observed_sha256": observed, "bytes": before.st_size,
                  "stable_during_read": stable, "kinds": row["kinds"]}
        checked.append(result)
        if observed != row["sha256"] or not stable:
            issues.append(result)
    except OSError as err:
        issues.append({"path": path, "error": str(err), "kinds": row["kinds"]})
output = {"schema": "bounded-six-geometry-readonly-rehash-0b33/v1",
          "expected_file_sha256": hashlib.sha256(expected_path.read_bytes()).hexdigest(),
          "checked_count": len(checked), "expected_count": len(expected),
          "checked_bytes": sum(x["bytes"] for x in checked),
          "counts_by_kind": {kind: sum(kind in x["kinds"] for x in checked)
              for kind in sorted({kind for x in expected.values() for kind in x["kinds"]})},
          "elapsed_seconds": time.time() - started, "issues": issues, "checked": checked,
          "limit": "Only recorded direct inputs, six owned outputs per module, local receipts/logs, and qualification JSON bodies were read. The full 34683-file borrowed-baseline inventory was not rehashed."}
out = Path(sys.argv[2])
out.write_text(json.dumps(output, indent=2) + "\n")
print(json.dumps({k: v for k, v in output.items() if k != "checked"}, indent=2))
raise SystemExit(1 if issues or len(checked) != len(expected) else 0)
