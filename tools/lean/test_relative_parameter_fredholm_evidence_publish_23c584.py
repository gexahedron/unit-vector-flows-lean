#!/usr/bin/env python3
"""Synthetic publisher transport tests; no GitHub, Lean, real evidence or push."""
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest import mock
import zipfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("fredholm_evidence_publisher", HERE / "relative_parameter_fredholm_evidence_publish_23c584.py")
P = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(P)
import test_relative_parameter_fredholm_evidence_23c584 as T
R = T.R
REPO = HERE.parent.parent
TEMPLATE = REPO / "ci/lean/relative-parameter-fredholm-evidence-publication-23c584.template.json"


def encoded(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2).encode() + b"\n"


def file_record(raw):
    return {"bytes": len(raw), "sha256": P.sha(raw), "git_blob": P.blob(raw)}


def consistent_fixture(short):
    # Independent review's shared RawSection origin, with nine nonrequired heads.
    def add_missing(rows):
        present = {row["name"] for row in rows}
        for head in T.EXPECTED[R.PREFIX + "RawSectionAudit"]["heads"]:
            if head["name"] not in present:
                rows.append({"name": head["name"], "module": R.PREFIX + "RawSection",
                             "private": False, "axioms": ["Classical.choice"],
                             "kind": head["kind"], "required_public": False, "required_type": None})
    return T.fixture(short, add_missing if short == "MovingAudit" else None).replace(
        b"Audit.lean:1:0: info: ", b"")


def fixture(directory):
    """Complete 131-file synthetic protocol packet, explicitly not build evidence."""
    root = Path(directory) / "bundle"
    store = R.EvidenceStore(root, 32 * 1024**2)
    vr = copy.deepcopy(T.REQUEST)
    vr["enabled"] = True
    p = vr["provider_to_bind"]
    p.update(run_id=11, run_attempt=1, job_id=12, artifact_id=13, artifact_bytes=1,
             artifact_name="lean-checkpoint-1", artifact_sha256="1" * 64,
             checkpoint_tar_sha256="2" * 64, checkpoint_tar_bytes=1, checkpoint_file_count=1,
             actual_workflow_commit="a" * 40, actual_workflow_git_blob="b" * 40,
             compiled_checkout="a" * 40, run_tag="123",
             producer_workspace_prefix="/work/repo", producer_state_prefix="/work/repo/.lean-ci",
             native_compiler_path="/native/bin/lean")
    vr_raw = encoded(vr)
    store.put("verification-request.json", vr_raw)
    store.put("expected-43-root-audit-heads.json", T.INVENTORY_RAW)
    roots = vr["expected_scope"]["sorted_plan_roots"]
    audits = vr["expected_scope"]["audits"]
    for module in roots:
        raw = consistent_fixture(module.rsplit(".", 1)[1]) if module in audits else b""
        store.put("progress/logs/" + module + ".log", raw)
    for name in ("plan.json", "summary.json", "strict-inherited.json"):
        store.json("progress/" + name, {"synthetic_transport_fixture": True})
    records = [{"module": module, "status": "passed", "exit_code": 0,
                "log_sha256": store.files["progress/logs/" + module + ".log"]["sha256"]} for module in roots]
    store.json("progress/strict-results.json", {"records": records})
    store.json("fresh-provenance.json", {"fresh_roots": 43, "audits": 6, "owned_inherited_outputs": 0,
                                        "imports": {module: {} for module in roots}})
    for name in ("run", "attempt", "job", "attempt-jobs", "artifact", "workflow-commit",
                 "workflow-only-comparison", "checkpoint"):
        store.json("metadata/" + name + ".json", {"synthetic_transport_fixture": True})
    for name in vr["unchanged_sources"]["git_blobs"]:
        store.put("proof-source/" + name, b"SYNTHETIC TRANSPORT FIXTURE, NOT SOURCE EVIDENCE\n")
    store.put("proof-source/" + p["workflow_path"], b"SYNTHETIC WORKFLOW, NOT EXECUTED\n")
    for row in vr["reviewed_contracts"]["final_active_selector_review_files"]:
        store.put("review-source/" + row["path"], b"SYNTHETIC REVIEW, NO ACCEPTANCE\n")
    store.json("source-bindings.json", {"synthetic_transport_fixture": True})
    store.json("diagnostics.json", {"acceptance": "diagnostics-only; not complete audit evidence"})
    counts = R.verify_audits(vr, T.INVENTORY, store)
    verification = {"schema": "relative-parameter-fredholm-evidence-23c584/v1",
                    "status": "evidence-consistent; independent mathematical review required",
                    "evidence_complete": True, "checkpoint_complete": True, "provider_authenticated": True,
                    "blueprint_status_change": False, "receiver_sha256": P.RECEIVER_SHA,
                    "request_sha256": P.sha(vr_raw), "fresh_roots_verified": 43,
                    "producer": p, "proof_source": vr["reviewed_proof_source"],
                    "compiled_checkout": p["compiled_checkout"], **counts}
    verification_raw = encoded(verification)
    (root / "verification.json").write_bytes(verification_raw)
    (root / "evidence-files.json").write_bytes(encoded({
        "complete_retained_files": store.files, "retained_bytes": store.bytes,
        "verification_sha256": P.sha(verification_raw)}))
    request = P.decode(TEMPLATE.read_bytes())
    request["enabled"] = True
    request["control"].update(publisher_git_blob=P.blob(Path(P.__file__).read_bytes()),
                              publisher_sha256=P.sha(Path(P.__file__).read_bytes()))
    request["receiver_provider"].update(run_id=21, run_attempt=1, job_id=22, workflow_id=23,
        event="push", branch="codex/23c584-receiver-synthetic-test", workflow_path=".github/workflows/test.yml",
        workflow_commit="c" * 40, workflow_git_blob="d" * 40, job_name="verify",
        required_successful_steps=["Verify complete evidence", "Upload complete evidence"],
        artifact_id=24, artifact_name="relative-parameter-fredholm-evidence-23c584-1",
        artifact_bytes=1, artifact_sha256="3" * 64)
    approved = request["accepted_evidence"]
    approved.update(proof_source=vr["reviewed_proof_source"], compiled_checkout=p["compiled_checkout"],
                    verification_sha256=P.sha(verification_raw),
                    evidence_files_sha256=P.sha((root / "evidence-files.json").read_bytes()),
                    verification_request_sha256=P.sha(vr_raw))
    approved["proof_provider"] = {key: p[key] for key in ("run_id", "run_attempt", "job_id", "artifact_id", "artifact_sha256")}
    approved["independent_review"].update(commit="e" * 40, path=P.DOCS + "synthetic-review.json",
                                          git_blob="f" * 40, sha256="4" * 64, bytes=1)
    request["publication"].update(seed_commit="f" * 40, expected_main_commit="f" * 40,
        expected_branch_head="f" * 40, branch="codex/23c584-fredholm-evidence-accepted-21",
        prefix=P.DOCS + "accepted-receiver-run-21-attempt-1/",
        files={path.relative_to(root).as_posix(): file_record(path.read_bytes())
               for path in root.rglob("*") if path.is_file()})
    return root, request


def accepted_review(request):
    approved = request["accepted_evidence"]
    return {"schema": P.REVIEW_SCHEMA, "action": P.ACTION, "decision": "accepted",
            "proof_source": approved["proof_source"], "compiled_checkout": approved["compiled_checkout"],
            "proof_provider": approved["proof_provider"], "receiver_provider": request["receiver_provider"],
            "verification_sha256": approved["verification_sha256"],
            "evidence_files_sha256": approved["evidence_files_sha256"],
            "verification_request_sha256": approved["verification_request_sha256"],
            "receiver_sha256": P.RECEIVER_SHA, "expected_counts": P.COUNTS,
            "complete_records_reviewed": True, "original_contract_reviewed": True,
            "active_selector_and_nine_cases_reviewed": True, "blueprint_status_change": False}


def write_zip(path, root, names=None, extra=None):
    names = names if names is not None else sorted(p.relative_to(root).as_posix()
                                                 for p in root.rglob("*") if p.is_file())
    with zipfile.ZipFile(path, "w", compression=zipfile.ZIP_DEFLATED) as zipped:
        for name in names:
            zipped.writestr(name, (root / name).read_bytes())
        if extra:
            extra(zipped)


def refresh_indexes(root, request):
    index = P.decode((root / "evidence-files.json").read_bytes())
    for name in index["complete_retained_files"]:
        raw = (root / name).read_bytes()
        index["complete_retained_files"][name] = {"bytes": len(raw), "sha256": P.sha(raw)}
    index["retained_bytes"] = sum(row["bytes"] for row in index["complete_retained_files"].values())
    index["verification_sha256"] = P.sha((root / "verification.json").read_bytes())
    (root / "evidence-files.json").write_bytes(encoded(index))
    request["publication"]["files"] = {path.relative_to(root).as_posix(): file_record(path.read_bytes())
                                      for path in root.rglob("*") if path.is_file()}
    request["accepted_evidence"]["verification_sha256"] = P.sha((root / "verification.json").read_bytes())
    request["accepted_evidence"]["evidence_files_sha256"] = P.sha((root / "evidence-files.json").read_bytes())


class PublisherFixture(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.directory = Path(self.temp.name)
        self.root, self.request = fixture(self.directory)

    def test_complete_real_six_format_parser_preserves_all_original_bytes(self):
        before = {name: (self.root / name).read_bytes() for name in self.request["publication"]["files"]}
        P.validate_request(self.request)
        result = P.verify_bundle(self.root, self.request, R)
        self.assertEqual({key: result[key] for key in P.COUNTS}, P.COUNTS)
        self.assertEqual(result["complete_definition_bodies"], 3)
        self.assertEqual(len(before), 131)
        self.assertEqual(before, {name: (self.root / name).read_bytes() for name in before})

    def test_full_zip_round_trip_preserves_every_original_file(self):
        archive = self.directory / "fixture.zip"
        write_zip(archive, self.root)
        staged = self.directory / "staged"
        result = P.unpack_exact(archive, self.request, staged)
        self.assertEqual(result["files"], 131)
        self.assertEqual(P.verify_bundle(staged, self.request, R)["required_checks_verified"], 70)

    def remove_original_and_rebind(self, name):
        (self.root / name).unlink()
        path = self.root / "evidence-files.json"
        value = P.decode(path.read_bytes())
        del value["complete_retained_files"][name]
        path.write_bytes(encoded(value))
        refresh_indexes(self.root, self.request)

    def test_missing_indexed_identity_source_fails_after_rebinding_inventory(self):
        name = "proof-source/JainFirst/Unconditional/ContinuationIdentityFace/Selected.lean"
        self.remove_original_and_rebind(name)
        with self.assertRaisesRegex(P.PublicationError, "Original full logs, receipts, sources"):
            P.verify_bundle(self.root, self.request, R)

    def test_missing_indexed_identity_log_fails_after_rebinding_inventory(self):
        name = "progress/logs/JainFirst.Unconditional.ContinuationIdentityFace.Selected.log"
        self.remove_original_and_rebind(name)
        with self.assertRaisesRegex(P.PublicationError, "Original full logs, receipts, sources"):
            P.verify_bundle(self.root, self.request, R)

    def test_positive_packet_contract_cannot_be_omitted_after_rebinding(self):
        path = self.root / "contracts/MovingAudit.json"
        values = P.decode(path.read_bytes())
        name = "JainFirst.Unconditional.RelativeContinuationFredholm.exists_retainedMovingCoefficientPacket_native_fredholm_onto"
        kept = [row for row in values if row["head"] != name]
        self.assertEqual(len(kept), len(values) - 1)
        path.write_bytes(encoded(kept))
        refresh_indexes(self.root, self.request)
        with self.assertRaises(P.PublicationError):
            P.verify_bundle(self.root, self.request, R)

    def test_old_69_check_receiver_claim_is_rejected_after_rebinding(self):
        path = self.root / "verification.json"
        value = P.decode(path.read_bytes())
        value["required_checks_verified"] = 69
        value["distinct_heads_verified"] = 66
        path.write_bytes(encoded(value))
        refresh_indexes(self.root, self.request)
        with self.assertRaisesRegex(P.PublicationError, "43/6/38/37/70/67"):
            P.verify_bundle(self.root, self.request, R)

    def test_missing_original_file_is_rejected(self):
        archive = self.directory / "missing.zip"
        names = sorted(self.request["publication"]["files"])[1:]
        write_zip(archive, self.root, names)
        with self.assertRaisesRegex(P.PublicationError, "complete exact file allowlist"):
            P.unpack_exact(archive, self.request, self.directory / "staged")

    def test_unlisted_extra_member_is_rejected(self):
        archive = self.directory / "extra.zip"
        write_zip(archive, self.root, extra=lambda z: z.writestr("not-reviewed.json", b"{}"))
        with self.assertRaisesRegex(P.PublicationError, "unlisted"):
            P.unpack_exact(archive, self.request, self.directory / "staged")

    def test_symlink_member_is_rejected(self):
        archive = self.directory / "link.zip"
        names = sorted(self.request["publication"]["files"])[1:]
        name = sorted(self.request["publication"]["files"])[0]
        def add_link(zipped):
            info = zipfile.ZipInfo(name)
            info.create_system = 3
            info.external_attr = (stat.S_IFLNK | 0o777) << 16
            zipped.writestr(info, b"elsewhere")
        write_zip(archive, self.root, names, add_link)
        with self.assertRaisesRegex(P.PublicationError, "Linked"):
            P.unpack_exact(archive, self.request, self.directory / "staged")

    def test_original_file_byte_corruption_is_rejected(self):
        path = self.root / "diagnostics.json"
        raw = path.read_bytes()
        path.write_bytes(b"X" + raw[1:])
        archive = self.directory / "corrupt.zip"
        write_zip(archive, self.root)
        with self.assertRaisesRegex(P.PublicationError, "member bytes differ"):
            P.unpack_exact(archive, self.request, self.directory / "staged")

    def test_unrelated_zip_directory_is_rejected(self):
        archive = self.directory / "directory.zip"
        write_zip(archive, self.root, extra=lambda z: z.writestr("unrelated/", b""))
        with self.assertRaisesRegex(P.PublicationError, "Unrelated"):
            P.unpack_exact(archive, self.request, self.directory / "staged")

    def test_incomplete_receiver_flag_is_rejected_even_with_rebound_hash(self):
        path = self.root / "verification.json"
        value = P.decode(path.read_bytes())
        value["evidence_complete"] = False
        path.write_bytes(encoded(value))
        refresh_indexes(self.root, self.request)
        with self.assertRaisesRegex(P.PublicationError, "incomplete"):
            P.verify_bundle(self.root, self.request, R)

    def test_wrong_semantic_counts_are_rejected_even_with_rebound_hash(self):
        path = self.root / "verification.json"
        value = P.decode(path.read_bytes())
        value["distinct_origins"] = 36
        path.write_bytes(encoded(value))
        refresh_indexes(self.root, self.request)
        with self.assertRaisesRegex(P.PublicationError, "43/6/38/37/70/67"):
            P.verify_bundle(self.root, self.request, R)

    def test_incomplete_retained_inventory_is_rejected(self):
        path = self.root / "evidence-files.json"
        value = P.decode(path.read_bytes())
        value["complete_retained_files"].pop("diagnostics.json")
        path.write_bytes(encoded(value))
        self.request["accepted_evidence"]["evidence_files_sha256"] = P.sha(path.read_bytes())
        with self.assertRaisesRegex(P.PublicationError, "exact archive"):
            P.verify_bundle(self.root, self.request, R)

    def test_missing_complete_definition_body_is_rejected(self):
        path = self.root / "contracts/MovingRegularAttachmentAudit.json"
        values = P.decode(path.read_bytes())
        value = next(row for row in values if "complete_definition_body" in row)
        value.pop("complete_definition_body")
        path.write_bytes(encoded(values))
        refresh_indexes(self.root, self.request)
        with self.assertRaisesRegex(P.PublicationError, "complete|Complete"):
            P.verify_bundle(self.root, self.request, R)

    def test_changed_multiline_compact_type_record_is_rejected(self):
        path = self.root / "contracts/CompactAudit.json"
        values = P.decode(path.read_bytes())
        values[0]["complete_type"] += "\nnot the original complete type"
        path.write_bytes(encoded(values))
        refresh_indexes(self.root, self.request)
        with self.assertRaisesRegex(P.PublicationError, "record differs"):
            P.verify_bundle(self.root, self.request, R)

    def test_exact_accepted_review_shape_passes(self):
        P.check_acceptance_review(accepted_review(self.request), self.request)

    def test_correct_but_pending_review_cannot_accept_publication(self):
        review = accepted_review(self.request)
        review["decision"] = "pending"
        with self.assertRaisesRegex(P.PublicationError, "pending"):
            P.check_acceptance_review(review, self.request)

    def test_review_of_another_proof_source_cannot_accept_publication(self):
        review = accepted_review(self.request)
        review["proof_source"] = "1" * 40
        with self.assertRaisesRegex(P.PublicationError, "exact proof"):
            P.check_acceptance_review(review, self.request)

    def test_review_of_another_receiver_artifact_cannot_accept_publication(self):
        review = copy.deepcopy(accepted_review(self.request))
        review["receiver_provider"]["artifact_id"] += 1
        with self.assertRaisesRegex(P.PublicationError, "exact proof"):
            P.check_acceptance_review(review, self.request)

    def test_review_of_another_report_cannot_accept_publication(self):
        review = accepted_review(self.request)
        review["verification_sha256"] = "1" * 64
        with self.assertRaisesRegex(P.PublicationError, "exact proof"):
            P.check_acceptance_review(review, self.request)

    def test_incomplete_original_contract_review_cannot_accept_publication(self):
        review = accepted_review(self.request)
        review["active_selector_and_nine_cases_reviewed"] = False
        with self.assertRaisesRegex(P.PublicationError, "pending"):
            P.check_acceptance_review(review, self.request)

    def test_authenticated_review_bytes_are_parsed_before_publication(self):
        p = self.request["receiver_provider"]
        review = accepted_review(self.request)
        review["decision"] = "pending"
        raw = encoded(review)
        approval = self.request["accepted_evidence"]["independent_review"]
        approval.update(git_blob=P.blob(raw), sha256=P.sha(raw), bytes=len(raw))
        run = {"id": p["run_id"], "repository": {"id": P.REPO_ID, "full_name": P.REPO},
               "head_sha": p["workflow_commit"], "head_branch": p["branch"], "event": p["event"],
               "workflow_id": p["workflow_id"], "path": p["workflow_path"],
               "run_attempt": p["run_attempt"], "status": "completed", "conclusion": "success"}
        job = {"id": p["job_id"], "run_id": p["run_id"], "head_sha": p["workflow_commit"],
               "name": p["job_name"], "status": "completed", "conclusion": "success",
               "run_attempt": p["run_attempt"],
               "steps": [{"name": name, "status": "completed", "conclusion": "success"}
                         for name in p["required_successful_steps"]]}
        artifact = {"id": p["artifact_id"], "name": p["artifact_name"], "size_in_bytes": p["artifact_bytes"],
                    "expired": False, "digest": "sha256:" + p["artifact_sha256"],
                    "workflow_run": {"id": p["run_id"], "head_sha": p["workflow_commit"]}}
        api = mock.Mock()
        api.json.side_effect = [run, run, job, {"total_count": 1, "jobs": [job]}, artifact]
        api.source.side_effect = [(b"synthetic workflow", p["workflow_git_blob"]),
                                  (Path(R.__file__).read_bytes(), P.RECEIVER_BLOB), (raw, approval["git_blob"])]
        with self.assertRaisesRegex(P.PublicationError, "pending"):
            P.authenticate_receiver(api, self.request)
        self.assertEqual(api.source.call_count, 3)

    def test_main_destination_is_rejected(self):
        self.request["publication"]["branch"] = "main"
        with self.assertRaisesRegex(P.PublicationError, "destination branch"):
            P.validate_request(self.request)

    def test_different_seed_and_main_is_rejected(self):
        self.request["publication"]["expected_main_commit"] = "a" * 40
        with self.assertRaisesRegex(P.PublicationError, "seeded"):
            P.validate_request(self.request)

    def test_blueprint_prefix_is_rejected(self):
        self.request["publication"]["prefix"] = "blueprint/evidence/"
        with self.assertRaisesRegex(P.PublicationError, "prefix"):
            P.validate_request(self.request)

    def test_oversized_git_file_is_rejected_without_truncating_it(self):
        self.request["publication"]["files"]["verification.json"]["bytes"] = 100 * 1024**2
        with self.assertRaisesRegex(P.PublicationError, "oversized"):
            P.validate_request(self.request)


class DisabledAndGit(unittest.TestCase):
    def test_disabled_request_has_no_git_api_import_or_output_effect(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with mock.patch.object(P, "bind_control") as control, mock.patch.object(P, "Git") as git:
                with self.assertRaisesRegex(P.PublicationError, "Execution disabled"):
                    P.main(["--request", str(TEMPLATE), "--request-sha256", "unbound",
                            "--control-root", str(root / "absent-control"), "--repo", str(root / "absent-repo"),
                            "--receipt", str(root / "absent-receipt.json")])
                control.assert_not_called()
                git.assert_not_called()
            self.assertEqual(list(root.iterdir()), [])

    def make_git(self, directory):
        root = Path(directory) / "repo"
        root.mkdir()
        git = P.Git(root)
        git.run("init", "--quiet")
        (root / "README.md").write_text("unchanged peer file\n")
        (root / "blueprint").mkdir()
        (root / "blueprint/milestones.json").write_text('{"status":"open"}\n')
        git.run("add", "--", "README.md", "blueprint/milestones.json")
        git.run("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                "commit", "--quiet", "-m", "synthetic seed")
        return git, git.text("rev-parse", "HEAD")

    def test_isolated_native_index_preserves_all_other_tree_bytes_and_worktree(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            git, seed = self.make_git(root)
            evidence = root / "evidence"
            evidence.mkdir()
            (evidence / "verification.json").write_bytes(b'{"synthetic":true}\n')
            (evidence / "complete.log").write_bytes(b"complete original bytes\n")
            files = {path.name: file_record(path.read_bytes()) for path in evidence.iterdir()}
            index_before = (git.root / ".git/index").read_bytes()
            prefix = P.DOCS + "accepted-receiver-run-21-attempt-1/"
            tree = P.stage_tree(git, seed, prefix, files, evidence, root / "isolated-index")
            self.assertEqual(git.changes(seed, tree), [("A", prefix + name) for name in sorted(files)])
            self.assertEqual(git.entries(seed, ["README.md", "blueprint/milestones.json"]),
                             git.entries(tree, ["README.md", "blueprint/milestones.json"]))
            self.assertEqual((git.root / ".git/index").read_bytes(), index_before)
            self.assertEqual(git.text("rev-parse", "HEAD"), seed)
            self.assertEqual(git.run("status", "--porcelain", "-z", "--untracked-files=all"), b"")

    def test_staged_file_change_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            git, seed = self.make_git(root)
            evidence = root / "evidence"
            evidence.mkdir()
            path = evidence / "verification.json"
            path.write_bytes(b"new")
            with self.assertRaisesRegex(P.PublicationError, "bytes changed"):
                P.stage_tree(git, seed, P.DOCS, {"verification.json": file_record(b"old")},
                             evidence, root / "isolated-index")

    def test_existing_destination_cannot_be_overwritten(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            git, seed = self.make_git(root)
            evidence = root / "evidence"
            evidence.mkdir()
            with self.assertRaisesRegex(P.PublicationError, "already exists"):
                P.stage_tree(git, seed, "blueprint/", {}, evidence, root / "isolated-index")

    def hook(self, directory, rows, main="a" * 40):
        root = Path(directory)
        fake_git = root / "git"
        fake_git.write_text("#!/usr/bin/env python3\nprint(" + repr(main + "\trefs/heads/main") + ")\n")
        fake_git.chmod(0o755)
        hook = root / "hook"
        hook.write_text(P.hook_source("b" * 40, "refs/heads/codex/23c584-evidence-test", "a" * 40, "a" * 40))
        hook.chmod(0o755)
        return subprocess.run([str(hook)], input=rows.encode(), stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, env={**os.environ, "PATH": str(root) + os.pathsep + os.environ["PATH"]},
                              check=False).returncode

    def test_hook_accepts_only_exact_advertised_fast_forward(self):
        with tempfile.TemporaryDirectory() as directory:
            row = "local " + "b" * 40 + " refs/heads/codex/23c584-evidence-test " + "a" * 40 + "\n"
            self.assertEqual(self.hook(directory, row), 0)

    def test_hook_rejects_moved_target_old_id(self):
        with tempfile.TemporaryDirectory() as directory:
            row = "local " + "b" * 40 + " refs/heads/codex/23c584-evidence-test " + "c" * 40 + "\n"
            self.assertEqual(self.hook(directory, row), 1)

    def test_hook_rejects_multiple_refs(self):
        with tempfile.TemporaryDirectory() as directory:
            row = "local " + "b" * 40 + " refs/heads/codex/23c584-evidence-test " + "a" * 40 + "\n"
            self.assertEqual(self.hook(directory, row + row), 1)

    def test_hook_rejects_moved_main(self):
        with tempfile.TemporaryDirectory() as directory:
            row = "local " + "b" * 40 + " refs/heads/codex/23c584-evidence-test " + "a" * 40 + "\n"
            self.assertEqual(self.hook(directory, row, "c" * 40), 1)

    def test_candidate_receipt_survives_a_failed_push_without_real_network(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            git, seed = self.make_git(root)
            git.run("remote", "add", "origin", "https://github.com/" + P.REPO + ".git")
            evidence = root / "evidence"
            evidence.mkdir()
            (evidence / "verification.json").write_bytes(b"synthetic full original report\n")
            files = {"verification.json": file_record((evidence / "verification.json").read_bytes())}
            request = {"publication": {"seed_commit": seed, "expected_main_commit": seed,
                "expected_branch_head": seed, "branch": "codex/23c584-fredholm-evidence-accepted-21",
                "prefix": P.DOCS + "accepted-receiver-run-21-attempt-1/", "files": files}}
            work = root / "work"
            work.mkdir()
            receipt = root / "receipt.candidate.json"
            original_run = git.run
            def reject_push(*args, **kwargs):
                if "push" in args:
                    self.assertTrue(receipt.is_file())
                    raise P.PublicationError("synthetic response failure, no network was attempted")
                return original_run(*args, **kwargs)
            binding = {"request_sha256": "1" * 64, "receiver_provider": {"artifact_id": 24, "artifact_sha256": "2" * 64}}
            with mock.patch.object(git, "remote", return_value=seed), \
                 mock.patch.object(git, "run", side_effect=reject_push):
                with self.assertRaisesRegex(P.PublicationError, "synthetic response failure"):
                    P.publish(git, request, evidence, work, receipt, binding)
            value = P.decode(receipt.read_bytes())
            self.assertEqual(value["stage"], "exact-candidate-prepared-before-push")
            self.assertEqual(value["parent"], seed)
            self.assertEqual(value["files"], files)
            self.assertEqual(value["request_sha256"], binding["request_sha256"])
            self.assertEqual(value["receiver_provider"], binding["receiver_provider"])
            self.assertEqual(git.text("rev-parse", value["publication_commit"] + "^1"), seed)
            self.assertEqual(git.text("rev-parse", value["publication_commit"] + "^{tree}"), value["publication_tree"])
            self.assertEqual(git.text("rev-parse", "HEAD"), seed)

    def test_alternate_push_url_is_rejected_before_publication(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            git, seed = self.make_git(root)
            git.run("remote", "add", "origin", "https://github.com/" + P.REPO + ".git")
            git.run("config", "remote.origin.pushurl", "https://example.invalid/unreviewed.git")
            request = {"publication": {"seed_commit": seed, "expected_main_commit": seed,
                "expected_branch_head": seed, "branch": "codex/23c584-fredholm-evidence-accepted-21",
                "prefix": P.DOCS + "accepted-receiver-run-21-attempt-1/", "files": {}}}
            with self.assertRaisesRegex(P.PublicationError, "effective publication"):
                P.publish(git, request, root / "absent-evidence", root / "absent-work",
                          root / "absent-receipt.json", {})
            self.assertFalse((root / "absent-receipt.json").exists())

    def test_authentication_scope_matches_the_exact_dot_git_remote(self):
        with tempfile.TemporaryDirectory() as directory:
            git = P.Git(directory, "synthetic-token")
            matched = git.text("config", "--get-urlmatch", "http.extraheader",
                               "https://github.com/" + P.REPO + ".git")
            self.assertEqual(matched, git.env["GIT_CONFIG_VALUE_0"])

    def test_credentials_and_git_overrides_are_environment_only(self):
        with tempfile.TemporaryDirectory() as directory:
            git = P.Git(directory, "synthetic-token", {"GIT_INDEX_FILE": "/bad/index",
                "GIT_WORK_TREE": "/bad/tree", "GIT_DIR": "/bad/git", "GH_TOKEN": "synthetic-token"})
            self.assertNotIn("GH_TOKEN", git.env)
            self.assertNotIn("GIT_INDEX_FILE", git.env)
            self.assertNotIn("GIT_DIR", git.env)
            self.assertNotIn("GIT_WORK_TREE", git.env)
            self.assertEqual(git.env["GIT_CONFIG_COUNT"], "1")
            self.assertEqual(list(Path(directory).iterdir()), [])


if __name__ == "__main__":
    unittest.main()
