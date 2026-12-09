#!/usr/bin/env python3
"""Bounded local checks of the scoped receiver, with synthetic archive data only."""
import ast
import copy
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parent
load = importlib.util.spec_from_file_location("scoped_receiver", ROOT / "receive_scoped.py")
receiver = importlib.util.module_from_spec(load)
load.loader.exec_module(receiver)
spec = json.loads((ROOT / "scoped-receiver-spec.json").read_text())
checks = []

old = ast.parse((ROOT / "receive.py").read_text())
new = ast.parse((ROOT / "receive_scoped.py").read_text())
get = lambda tree: next(node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == "inspect_audit")
assert ast.dump(get(old), include_attributes=False) == ast.dump(get(new), include_attributes=False)
checks.append("complete-audit-function-AST-identical-to-reviewed-original")

paths = ["source/" + path for path in spec["pinned_files_sha256"]]
paths += ["run/strict/" + module.replace(".", "/") + suffix
          for module in spec["implementation_roots"] + spec["audit_roots"] for suffix in sorted(receiver.SIX)]
paths += ["run/plan.json"]
bodies = {path: ("synthetic transport fixture: " + path + "\n").encode() for path in paths}
manifest = {
    "schema": "continuation-finite-energy-scoped-check-evidence-4210/v1",
    "files": {path: {"bytes": len(body), "sha256": hashlib.sha256(body).hexdigest()} for path, body in bodies.items()},
    "uncompressed_bytes": sum(map(len, bodies.values())),
    "action": spec["action"], "owned_roots": sorted(spec["implementation_roots"] + spec["audit_roots"]),
    "audit_roots": spec["audit_roots"], "proof_source_reference": spec["proof_head"],
    "build_status": "strict-roots-passed-review-required", "strict_results_present": True,
    "borrowed_inventory_present": True, "borrowed_dependency_files_included": False,
    "acceptance": "compiler-evidence-only-independent-axiom-and-original-contract-review-required",
}

def case(label, change=None, reject=True):
    fixture = copy.deepcopy(manifest)
    entries = list(bodies.items())
    settings = {"external_differs": False, "symlink": None}
    if change:
        change(fixture, entries, settings)
    raw = json.dumps(fixture, indent=2).encode()
    with tempfile.TemporaryDirectory(prefix="scoped-receiver-format-4210-", dir=ROOT) as directory:
        root = Path(directory)
        archive = root / "evidence.tar.gz"
        with tarfile.open(archive, "w:gz") as tar:
            info = tarfile.TarInfo("manifest.json")
            info.size = len(raw)
            tar.addfile(info, io.BytesIO(raw))
            for path, body in entries:
                info = tarfile.TarInfo(path)
                if settings["symlink"] == path:
                    info.type, info.linkname = tarfile.SYMTYPE, "/tmp/not-written"
                    tar.addfile(info)
                else:
                    info.size = len(body)
                    tar.addfile(info, io.BytesIO(body))
        output = root / "verified"
        output.mkdir()
        try:
            receiver.verify_scoped_archive(archive, receiver.sha(archive),
                raw + b"\n" if settings["external_differs"] else raw, spec, output)
        except (ValueError, KeyError):
            assert reject, label
        else:
            assert not reject, label
    checks.append(label)

case("valid-full-small-envelope-accepted-for-transport-only", reject=False)
case("different-inner-outer-manifest-rejected", lambda m,e,s: s.update(external_differs=True))
case("duplicate-member-rejected", lambda m,e,s: e.append(e[0]))
case("missing-listed-member-rejected", lambda m,e,s: e.pop())
case("unsafe-traversal-member-rejected", lambda m,e,s: e.append(("../escape", b"no")))
case("nonregular-member-rejected", lambda m,e,s: s.update(symlink=e[0][0]))
case("changed-member-body-rejected", lambda m,e,s: e.__setitem__(0, (e[0][0], b"x" * len(e[0][1]))))
case("unlisted-member-rejected", lambda m,e,s: e.append(("run/unlisted.json", b"{}")))
report = {
    "scope": "syntax-and-synthetic-envelope-only-no-provider-acceptance-or-proof-build",
    "checks": checks, "passed": len(checks),
    "receiver_sha256": receiver.sha(ROOT / "receive_scoped.py"),
    "spec_sha256": receiver.sha(ROOT / "scoped-receiver-spec.json"),
    "actual_successful_producer_packet_reviewed": False,
}
(ROOT / "scoped-receiver-local-checks.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
