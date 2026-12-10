#!/usr/bin/env python3
"""Offline batch-control boundary fixtures; no Lean, network, or proof acceptance."""
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import tempfile
import types

ROOT = Path("/home/agent/jain-rawdisc-ea06")
STAGED = ROOT / "batch-draft/tools/lean/disc_raw_full_convergence_ea06_staged.py"
OLD = ROOT / "batch-review/previous-staged.py"
CACHE = ROOT / "batch-draft/tools/lean/disc_raw_full_convergence_ea06_prerequisite_cache.py"
EXPECTED = "57972ffc450d69427aab290d2420792788108fafb98a6da275116c1c4448fb9e"
CACHE_SHA = "aa5270c01051b41bbc35c5491786a84967619e0531f3987832282f1649b2d714"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, sort_keys=True) + "\n")

def fail(call):
    try:
        call()
    except (ValueError, FileNotFoundError):
        return
    raise AssertionError("A deliberately changed boundary was admitted")

def module():
    spec = importlib.util.spec_from_file_location("fixture_staged", STAGED)
    item = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(item)
    return item

class Fixture:
    def __init__(self, root, mutation=None):
        self.m = module()
        self.repo, self.out = root / "repo", root / "out"
        self.repo.mkdir(); self.out.mkdir()
        self.run = root / "run"; self.run.mkdir()
        self.runtime = root / "runtime"; self.runtime.write_bytes(b"fixed runtime")
        self.source = self.repo / "source"; self.source.write_bytes(b"fixed source")
        self.native = root / "native"; self.native.write_bytes(b"fixed native")
        self.package = root / "package"; self.package.write_bytes(b"fixed package")
        self.runtime_sha, self.source_sha = digest(self.runtime), digest(self.source)
        self.ordered = ["Fixture.Dependency" + str(i) for i in range(1, 85)]
        self.parts = [".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig"]
        self.calls, self.runtime_checks, self.package_checks = [], 0, 0
        self.mutation = mutation
        self.base = types.SimpleNamespace(PROOF="fixture-proof", PARTS=self.parts,
            EXTRA=self.ordered, controls=self.controls, package_inventory=self.inventory,
            verify_overlay=lambda repo, state: None)
        self.m.resources = lambda repo: {"fixture": True}
        self.m.notice = lambda text: None
        self.m.run_path = lambda base, repo: self.run
        self.m.controller_files = lambda base: {"fixture-controller": "unchanged"}
        self.m.stage_environment = lambda: {"fixture": "unchanged"}
        self.m.check_binding = self.binding
        self.m.prerequisite = self.one
        write(self.run / "plan.json", {"fixture": "plan"})
        write(self.out / "staged-binding.json", {"prerequisite_order": self.ordered})
        for name in ("runtime-qualification.json", "source-graph.json",
                     "donor-source-equality.json", "native-retry-scope.json", "identity.json"):
            write(self.out / name, {"fixture": name})
        write(self.out / "native-hydration.json", {"exit_code": 0})
        write(self.out / "inherited-artifacts.json", {"Fixture.Native": {str(self.native): digest(self.native)}})
        write(self.out / "external-library-artifacts.json", self.inventory(self.repo))
        write(self.out / "staged-hydration-binding.json", {
            "admission_sha256": digest(self.out / "staged-binding.json"),
            "native_hydration_sha256": digest(self.out / "native-hydration.json"),
            "inherited_sha256": digest(self.out / "inherited-artifacts.json"),
            "external_sha256": digest(self.out / "external-library-artifacts.json")})

    def controls(self, repo, out):
        self.runtime_checks += 1
        if digest(self.runtime) != self.runtime_sha:
            raise ValueError("fixture runtime changed")

    def binding(self, base, repo, out):
        if digest(self.source) != self.source_sha:
            raise ValueError("fixture source changed")
        return {"fixture": True}

    def inventory(self, repo):
        self.package_checks += 1
        return {"Fixture.Package": digest(self.package)}

    def one(self, base, repo, out, ci, index):
        rows = self.m.prerequisite_records(base, out)
        if len(rows) != index - 1:
            raise ValueError("fixture order changed")
        if self.mutation == "fail-seven" and index == 7:
            raise ValueError("deliberate fixture dependency failure")
        self.calls.append(index)
        name = self.ordered[index - 1]
        paths = {}
        for suffix in self.parts:
            p = self.repo / "facets" / (name + suffix)
            p.parent.mkdir(exist_ok=True)
            p.write_bytes((name + suffix).encode())
            paths[str(p)] = digest(p)
        row = {"module": name, "status": "passed", "outputs_sha256": paths,
               "acceptance": "fixture-only; no compiler"}
        self.m.once(self.out / "prerequisite-receipts" / (name + ".json"), row)
        if index == 12:
            if self.mutation == "runtime":
                self.runtime.write_bytes(b"changed")
            elif self.mutation == "source":
                self.source.write_bytes(b"changed")
            elif self.mutation == "native":
                self.native.write_bytes(b"changed")
            elif self.mutation == "package":
                self.package.write_bytes(b"changed")
            elif self.mutation == "metadata":
                write(self.out / "source-graph.json", {"fixture": "changed"})
            elif self.mutation == "earlier-facet":
                (self.repo / "facets" / (self.ordered[0] + self.parts[0])).write_bytes(b"changed")

    def batch(self, first):
        # This is the actual main entry's pre-runtime call, with a finite fixture.
        self.controls(self.repo, self.out)
        self.m.prerequisite_batch(self.base, self.repo, self.out, None, first)
        stage = "prerequisite-batch-" + str(first)
        self.m.once(self.out / "staged-finishes" / (stage + ".json"),
                    {"stage": stage, "exit_code": 0})

def main():
    assert digest(STAGED) == EXPECTED and digest(CACHE) == CACHE_SHA
    old = {x.name: ast.dump(x, include_attributes=False) for x in ast.parse(OLD.read_bytes()).body
           if isinstance(x, (ast.FunctionDef, ast.ClassDef))}
    new = {x.name: ast.dump(x, include_attributes=False) for x in ast.parse(STAGED.read_bytes()).body
           if isinstance(x, (ast.FunctionDef, ast.ClassDef))}
    unchanged = sorted(set(old) - {"checkpoint", "main"})
    assert all(new[name] == old[name] for name in unchanged)
    assert new["strict"] == old["strict"] and new["prerequisite"] == old["prerequisite"]
    checks = [{"check": "all prior definitions except checkpoint/main AST-identical",
               "passed": True, "count": len(unchanged)},
              {"check": "historical prerequisite helper byte-identical", "passed": True}]
    with tempfile.TemporaryDirectory(prefix="ea06-batch-boundary-") as temp:
        root = Path(temp)
        for mutation in ("runtime", "source", "native", "package", "metadata", "earlier-facet", "fail-seven"):
            location = root / mutation; location.mkdir()
            f = Fixture(location, mutation)
            fail(lambda: f.batch(1))
            assert not (f.out / "prerequisite-batches/1.json").exists()
            fail(lambda: f.m.require_completed_batches(f.base, f.repo, f.out))
            checks.append({"check": "reject " + mutation + " change without successful batch", "passed": True})
        location = root / "complete"; location.mkdir()
        f = Fixture(location)
        fail(lambda: f.m.prerequisite_batch(f.base, f.repo, f.out, None, 2))
        assert not f.calls
        checks.append({"check": "reject noncanonical batch start", "passed": True})
        for first in range(1, 85, 12):
            f.batch(first)
        f.m.require_completed_batches(f.base, f.repo, f.out)
        assert f.calls == list(range(1, 85))
        assert f.runtime_checks == 14 and f.package_checks == 15
        for first in range(1, 85, 12):
            b = f.m.read(f.out / "prerequisite-batches" / (str(first) + ".json"))
            assert b["before"] == b["after"] and len(b["modules"]) == 12
            assert b["prefix_output_facets_rechecked"] == (first + 11) * 6
        checks.append({"check": "exact84 ordered calls, seven full boundaries and504 final facets", "passed": True})
        path = f.out / "prerequisite-receipts" / (f.ordered[0] + ".json")
        original = path.read_bytes(); path.write_bytes(original + b" ")
        fail(lambda: f.m.require_completed_batches(f.base, f.repo, f.out))
        path.write_bytes(original)
        checks.append({"check": "reject changed individual receipt at strict admission", "passed": True})
        missing = f.out / "staged-finishes/prerequisite-batch-73.json"
        original = missing.read_bytes(); missing.unlink()
        fail(lambda: f.m.require_completed_batches(f.base, f.repo, f.out))
        missing.write_bytes(original)
        checks.append({"check": "reject missing final batch finish before strict", "passed": True})
    report = {"schema": "ea06-disc-raw-batch-boundary-fixtures/v1", "staged_sha256": digest(STAGED),
        "previous_staged_sha256": digest(OLD), "unchanged_cache_sha256": digest(CACHE),
        "harness_sha256": digest(Path(__file__)), "checks": checks, "passed": len(checks),
        "scope": "Offline finite control-boundary fixtures only; no Lean, network, real cache or proof packet execution",
        "acceptance": "none"}
    dest = ROOT / "batch-review/boundary-checks.json"
    dest.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"path": str(dest), "sha256": digest(dest), "passed": len(checks)}))

if __name__ == "__main__":
    main()
