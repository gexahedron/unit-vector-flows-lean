#!/usr/bin/env python3
"""Synthetic regression tests for the independent evidence acceptance gates.

These are checker tests, not compiler evidence. They never construct or publish
an acceptance report for an actual Lean run. No producer modules are imported.
"""
from __future__ import annotations

import copy
from contextlib import contextmanager
import importlib.util
import json
from pathlib import Path
from types import SimpleNamespace
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("independent_evidence_validator", HERE / "validate_evidence.py")
v = importlib.util.module_from_spec(spec)
assert spec.loader is not None
spec.loader.exec_module(v)


def encoded(value):
    return (json.dumps(value, sort_keys=True) + "\n").encode()


def audit_fixture():
    rows = [{"name": name, "module": owner, "private": False,
             "required_public": True, "kind": kind, "axioms": sorted(v.STD3)}
            for name, (owner, kind) in v.REQUIRED.items()]
    rows.extend({"name": "_private." + owner + ".0.helper", "module": owner,
                 "private": True, "required_public": False, "kind": "definition",
                 "axioms": sorted(v.STD3)} for owner in v.OWNERS)
    origins = [{"module": owner,
                "declarations": sum(r["module"] == owner for r in rows),
                "private": 1,
                "required_public": sum(r["module"] == owner and r["required_public"] for r in rows)}
               for owner in v.OWNERS]
    summary = {"origins": 9, "declarations": 53, "private": 9,
               "required_public": 44, "distinct_axioms": sorted(v.STD3)}
    return {"AXIOMS": rows, "ORIGIN": origins, "SUMMARY": [summary]}


def audit_blobs(data):
    lines = ["DISC_EQUATION_CONTINUITY_" + kind + " " + json.dumps(row)
             for kind in ("AXIOMS", "ORIGIN", "SUMMARY") for row in data[kind]]
    return {"run/logs/" + v.AUDIT + ".log": ("\n".join(lines) + "\n").encode()}


def build_fixture():
    repo = "/home/runner/work/unit-vector-flows-lean/unit-vector-flows-lean"
    strict = repo + "/.lean-ci/runs/1000000000/strict"
    native = "/home/runner/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
    abi = v.sha(json.dumps(v.IDENTITY, sort_keys=True).encode())[:32]
    gate = repo + "/.lean-ci/toolchains/" + abi + "/bin/lean"
    borrowed_path = strict + "/JainFirst/ImportedDependency.olean"
    borrowed_digest = v.sha(b"synthetic borrowed dependency")
    borrowed = {borrowed_path: {
        "source": repo + "/.lake/build/lib/lean/JainFirst/ImportedDependency.olean",
        "sha256": borrowed_digest}}
    inherited = {"owned_roots": v.ROOTS, "inputs_stable": True, "borrowed": borrowed}
    records, hashes, blobs, metadata, generated, driver = [], {}, {}, {}, {}, []
    order = v.OWNERS + [v.AUDIT]
    for i, module in enumerate(order):
        direct = order[:i] if module == v.AUDIT else order[max(0, i - 1):i]
        source = ("module\n" + "".join("public import " + dep + "\n" for dep in direct)).encode()
        hashes[module] = v.sha(source)
        blobs["source/" + v.source_path(module)] = source
        stem = module.replace(".", "/")
        arguments = ["-DwarningAsError=true", "-j1", "-M10000", "-o",
                     strict + "/" + stem + ".olean", "-i", strict + "/" + stem + ".ilean",
                     repo + "/" + v.source_path(module)]
        command = [native, *arguments]
        invocation = [gate, *arguments]
        inputs = {borrowed_path: borrowed_digest}
        for dep in direct:
            for rel, digest in generated[dep].items():
                inputs[str(Path(strict).parent / rel)] = digest
        produced = {}
        for suffix in (".olean", ".ilean", ".olean.private", ".olean.server", ".ir", ".ir.sig"):
            rel = "strict/" + stem + suffix
            data = ("synthetic fresh output: " + rel).encode()
            produced[rel] = v.sha(data)
            metadata["run/" + rel] = {"sha256": v.sha(data), "bytes": len(data), "mtime": 100.5 + 2 * i}
        generated[module] = produced
        log_name = "run/logs/" + module + ".log"
        blobs[log_name] = b""
        records.append({"module": module, "status": "passed", "exit_code": 0,
                        "inputs_stable": True, "source_sha256": hashes[module],
                        "compiler_sha256": v.IDENTITY["compiler_sha256"],
                        "compiler_command": command, "command": invocation,
                        "started_unix": 100 + 2 * i, "elapsed_seconds": 1,
                        "log_sha256": v.sha(b""), "imports_sha256": inputs,
                        "outputs_sha256": produced})
        driver.append("+ " + " ".join(invocation))
    plan = {"schema": "jain-lean-checkpoint-v1", "source_commit": "integration",
            "action": v.ACTION, "roots": v.ROOTS, "audits": [v.AUDIT],
            "whole_project": False, "base": "base", "comparison_base": "base",
            "changed_paths": [], "source_sha256": hashes}
    summary = {"schema": plan["schema"], "plan": plan, "identity": copy.deepcopy(v.IDENTITY),
               "status": "strict-roots-passed-review-required", "exit_code": 0,
               "started_unix": 90, "finished_unix": 150, "elapsed_seconds": 60}
    manifest = {"build_status": summary["status"], "strict_results_present": True,
                "borrowed_inventory_present": True}
    blobs["run/logs/incremental.log"] = b"Synthetic fixture only; not a compiler run.\n"
    blobs["run/logs/fresh-driver.log"] = ("\n".join(driver) + "\n").encode()
    return SimpleNamespace(repo=Path(repo), strict=strict, plan=plan, summary=summary,
                           results={"records": records, "audits": [v.AUDIT]}, inherited=inherited,
                           manifest=manifest, blobs=blobs, metadata=metadata, hashes=hashes)


def check_build(fixture):
    for name in ("plan", "summary", "strict-results", "strict-inherited"):
        key = {"strict-results": "results", "strict-inherited": "inherited"}.get(name, name)
        fixture.blobs["run/" + name + ".json"] = encoded(getattr(fixture, key))
    for name, data in fixture.blobs.items():
        fixture.metadata[name] = {"sha256": v.sha(data), "bytes": len(data), "mtime": 151}
    with patch.object(v, "git", return_value=""):
        return v.verify_build(fixture, "integration", "base", fixture.manifest,
                              fixture.blobs, fixture.metadata, fixture.hashes)


@contextmanager
def external_fixture():
    with TemporaryDirectory(prefix="jain-independent-checker-test-") as temporary:
        root = Path(temporary)
        head, base, event, integration, checkout, current_pr_base = [c * 40 for c in "123456"]
        common_repo = {"full_name": v.REPOSITORY}
        run = {"id": 42, "run_attempt": 1, "repository": common_repo, "head_repository": common_repo,
               "path": v.WORKFLOW, "name": v.WORKFLOW_NAME, "workflow_id": v.WORKFLOW_ID,
               "event": "pull_request", "head_branch": v.BRANCH, "head_sha": head,
               "status": "completed", "conclusion": "success",
               "pull_requests": [{"number": 124, "head": {"sha": head}, "base": {"sha": event}}]}
        job = {"id": 43, "name": "check", "run_id": 42, "run_attempt": 1, "head_sha": head,
               "status": "completed", "conclusion": "success",
               "steps": [{"name": n, "status": "completed", "conclusion": "success"} for n in v.STEPS]}
        pr = {"number": 124, "head": {"ref": v.BRANCH, "sha": head, "repo": common_repo},
              "base": {"sha": current_pr_base, "repo": common_repo}}
        commit = {"sha": integration, "parents": [{"sha": base}, {"sha": head}]}
        action = {"id": v.ACTION, "status": "OPEN", "obligation": "Unchanged full original equation contract"}
        snapshot = root / v.ORIGINAL
        snapshot.parent.mkdir(parents=True)
        snapshot.write_bytes(encoded(action))
        (root / "blueprint/milestones.json").write_bytes(encoded({"actions": [action]}))
        args = SimpleNamespace(repo=root, head=head, run_api=root / "run.json", jobs_api=root / "jobs.json",
                               pr_api=root / "pr.json", integration_api=root / "commit.json", job_log=root / "job.log")
        args.job_log.write_text(
            f"Checked integration {integration} against actual base {base}; event base {event}\n"
            "python3 tools/lean/ci.py build --plan .lean-ci/plan.json --fresh --jobs 1 --memory-mib 10000\n")
        f = SimpleNamespace(args=args, run=run, jobs={"jobs": [job]}, pr=pr, commit=commit,
                            action=action, head=head, base=base, event=event, integration=integration,
                            checkout=checkout, calls=[], bad_ancestry=False, bad_git_parent=False, bad_control=False)
        yield f


def check_external(f):
    for key, value in (("run_api", f.run), ("jobs_api", f.jobs), ("pr_api", f.pr), ("integration_api", f.commit)):
        getattr(f.args, key).write_bytes(encoded(value))
    control_name, control_body = "tools/reviewed-control.py", b"Synthetic independently pinned control.\n"

    def fake_git(repo, *args, binary=False):
        f.calls.append(args)
        if args == ("rev-list", "--parents", "-n", "1", f.integration):
            return " ".join([f.integration, f.event if f.bad_git_parent else f.base, f.head])
        if args == ("merge-base", "--is-ancestor", f.event, f.base):
            if f.bad_ancestry:
                raise v.Rejected("Synthetic Git graph rejects event-base ancestry")
            return ""
        if args == ("rev-parse", "HEAD"):
            return f.checkout
        if args == ("merge-base", "--is-ancestor", f.head, f.checkout):
            return ""
        if args == ("diff", "--name-only", f.head, f.checkout, "--"):
            return v.EVIDENCE_DIR + "synthetic-delivery-review.md"
        if len(args) == 2 and args[0] == "show":
            revision, name = args[1].split(":", 1)
            if revision in (f.head, f.integration) and name == control_name:
                return b"Changed control" if f.bad_control else control_body
            if revision in (f.head, f.integration) and name == v.ORIGINAL:
                return encoded(f.action)
            if revision in (f.head, f.integration, v.ORIGINAL_CLAIM) and name == "blueprint/milestones.json":
                return encoded({"actions": [f.action]})
        raise AssertionError("Unexpected Git request in fixture: " + repr(args))

    with patch.object(v, "PINS", {control_name: v.sha(control_body)}), patch.object(v, "git", side_effect=fake_git):
        return v.verify_external(f.args)


class AuditTests(unittest.TestCase):
    def test_complete_public_and_private_inventory(self):
        summary, origins = v.verify_audit(audit_blobs(audit_fixture()))
        self.assertEqual((summary["declarations"], summary["private"], len(origins)), (53, 9, 9))

    def assert_rejected(self, change):
        data = audit_fixture()
        change(data)
        with self.assertRaises(v.Rejected):
            v.verify_audit(audit_blobs(data))

    def test_duplicate_origin(self):
        self.assert_rejected(lambda d: d["ORIGIN"].__setitem__(1, d["ORIGIN"][0]))

    def test_nonstandard_axiom_in_private_origin(self):
        self.assert_rejected(lambda d: d["AXIOMS"][-1]["axioms"].append("sorryAx"))

    def test_missing_required_public_head(self):
        self.assert_rejected(lambda d: d["AXIOMS"].pop(0))

    def test_omitted_private_row_disagrees_with_counts(self):
        self.assert_rejected(lambda d: d["AXIOMS"].pop())

    def test_required_head_made_private(self):
        self.assert_rejected(lambda d: d["AXIOMS"][0].__setitem__("private", True))

    def test_originating_axiom_kind(self):
        self.assert_rejected(lambda d: d["AXIOMS"][-1].__setitem__("kind", "axiom"))

    def test_wrong_actual_owner_of_required_head(self):
        self.assert_rejected(lambda d: d["AXIOMS"][0].__setitem__("module", v.OWNERS[1]))


class BuildTests(unittest.TestCase):
    def assert_rejected(self, change):
        fixture = build_fixture()
        change(fixture)
        with self.assertRaises(v.Rejected):
            check_build(fixture)

    def test_complete_ten_roots_and_sixty_outputs(self):
        records, borrowed, outputs = check_build(build_fixture())
        self.assertEqual((len(records), len(borrowed), len(outputs)), (10, 1, 60))

    def test_missing_audit_private_input_companion(self):
        self.assert_rejected(lambda f: f.results["records"][-1]["imports_sha256"].pop(
            f.strict + "/" + v.OWNERS[0].replace(".", "/") + ".olean.private"))

    def test_old_output_timestamp(self):
        def mutate(f):
            f.metadata[next(iter(f.metadata))]["mtime"] = 1
        self.assert_rejected(mutate)

    def test_duplicate_record(self):
        self.assert_rejected(lambda f: f.results["records"].__setitem__(1, f.results["records"][0]))

    def test_missing_private_output(self):
        def mutate(f):
            produced = f.results["records"][0]["outputs_sha256"]
            produced.pop(next(p for p in produced if p.endswith(".olean.private")))
        self.assert_rejected(mutate)

    def test_missing_warning_gate(self):
        self.assert_rejected(lambda f: f.results["records"][0]["compiler_command"].pop(1))

    def test_owned_output_in_initial_inherited_namespace(self):
        def mutate(f):
            rel = v.OWNERS[0].replace(".", "/") + ".olean"
            f.inherited["borrowed"][f.strict + "/" + rel] = {
                "source": str(f.repo / ".lake/build/lib/lean" / rel), "sha256": v.sha(b"stale owned")}
        self.assert_rejected(mutate)

    def test_passed_label_with_nonzero_exit(self):
        self.assert_rejected(lambda f: f.results["records"][0].__setitem__("exit_code", 1))

    def test_substituted_output_body(self):
        def mutate(f):
            f.metadata[next(iter(f.metadata))]["sha256"] = v.sha(b"substituted")
        self.assert_rejected(mutate)

    def test_stale_owned_import_outside_fresh_namespace(self):
        def mutate(f):
            inputs = f.results["records"][1]["imports_sha256"]
            fresh = f.strict + "/" + v.OWNERS[0].replace(".", "/") + ".olean"
            inputs[str(f.repo / ".lake/build/lib/lean" / (v.OWNERS[0].replace(".", "/") + ".olean"))] = inputs.pop(fresh)
        self.assert_rejected(mutate)

    def test_unstable_inputs(self):
        self.assert_rejected(lambda f: f.inherited.__setitem__("inputs_stable", False))


class FormatTests(unittest.TestCase):
    def test_duplicate_json_keys(self):
        with self.assertRaises(v.Rejected):
            v.loads('{"accepted":false,"accepted":true}')

    def test_archive_path_traversal_and_aliases(self):
        for name in ("../source", "/source", "run/../source", "./source", "run//log", "run\\log", "run/./log"):
            with self.subTest(path=name), self.assertRaises(v.Rejected):
                v.path_checked(name)


class ExternalBindingTests(unittest.TestCase):
    def test_distinct_event_actual_and_current_pr_bases(self):
        with external_fixture() as f:
            result = check_external(f)
            self.assertEqual(result[2:6], (f.integration, f.base, f.event, f.checkout))
            self.assertIn(("merge-base", "--is-ancestor", f.event, f.base), f.calls)

    def test_api_parent_cannot_be_substituted_by_event_base(self):
        with external_fixture() as f:
            f.commit["parents"][0]["sha"] = f.event
            with self.assertRaises(v.Rejected):
                check_external(f)

    def test_actual_git_parent_must_match_api_and_official_log(self):
        with external_fixture() as f:
            f.bad_git_parent = True
            with self.assertRaises(v.Rejected):
                check_external(f)

    def test_event_base_must_be_git_ancestor_of_actual_base(self):
        with external_fixture() as f:
            f.bad_ancestry = True
            with self.assertRaises(v.Rejected):
                check_external(f)

    def test_current_original_action_field_cannot_change(self):
        with external_fixture() as f:
            (f.args.repo / "blueprint/milestones.json").write_bytes(encoded({"actions": [{**f.action, "status": "DONE"}]}))
            with self.assertRaises(v.Rejected):
                check_external(f)

    def test_reviewed_control_bytes_cannot_change(self):
        with external_fixture() as f:
            f.bad_control = True
            with self.assertRaises(v.Rejected):
                check_external(f)


if __name__ == "__main__":
    unittest.main(verbosity=2)
