"""Collect independent strict-root errors after a terminal primary failure.

This never creates an acceptance candidate. The original failed step, console,
closure and scheduler status remain authoritative. Every diagnostic uses the
unchanged bounded compiler queue and exact source/import/receipt guards.
"""
import json
import os
import re
import sys

from ci_common import BUILD, REPO, SCRIPTS, SPEC, SOURCE_HEAD, guard, require, sha, write_json


STATE_FILES = {"current-closure.json", "exact-import-closure.json", "replay-status.json"}


def restore_main_state():
    """Also called by packaging, so a timed-out diagnostic cannot hide failure."""
    marker = BUILD / "diagnostics/main-state.json"
    if not marker.exists():
        return False
    guard()
    saved = json.loads(marker.read_text())
    require(saved["run_id"] == os.environ["GITHUB_RUN_ID"]
            and saved["source_commit"] == SOURCE_HEAD and set(saved["files"]) == STATE_FILES,
            "Diagnostic state belongs to another run/source")
    require(not (BUILD / "continuation-boundary-collar-acceptance-candidate.json").exists(),
            "Diagnostics must never accompany an acceptance candidate")
    require(sha(BUILD / "ci-console.log") == saved["main_console_sha256"],
            "Primary failed console changed during diagnostics")
    for name, digest in saved["files"].items():
        source = BUILD / "diagnostics/main-state" / name
        require(source.is_file() and not source.is_symlink() and sha(source) == digest,
                "Saved primary state changed: " + name)
        (BUILD / name).write_bytes(source.read_bytes())
    return True


def main():
    guard()
    require(os.environ.get("CONTINUATION_PRIMARY_OUTCOME") == "failure",
            "Run diagnostics only after the primary validation step failed")
    require(not (BUILD / "continuation-boundary-collar-acceptance-candidate.json").exists(),
            "A successful primary candidate must never enter diagnostic mode")
    status = json.loads((BUILD / "replay-status.json").read_text())
    require(status["failed"] is True and status["running"] == []
            and status["targets"] == SPEC["targets"],
            "Primary compiler queue did not terminate with a recorded failure")
    require(sha(BUILD / "lean_build.py") == sha(SCRIPTS / "lean_build.py"),
            "Diagnostic compiler driver differs from the exact reviewed helper")
    sys.path.insert(0, str(BUILD))
    import lean_build as B
    from verify_imports import verify_exact_imports

    nodes = B.closure(SPEC["targets"])
    B.configure_source_replay(nodes)
    main_failures = set(re.findall(r"^FAILED ([A-Za-z0-9_.]+)$",
                                  (BUILD / "ci-console.log").read_text(), re.MULTILINE))
    require(main_failures and main_failures <= set(nodes),
            "Primary failure has no concrete compiler module; do not bypass setup/audit failures")
    output = BUILD / "diagnostics"
    require(not output.exists(), "Refusing to overwrite previous diagnostics")
    (output / "main-state").mkdir(parents=True)
    saved = {}
    for name in sorted(STATE_FILES):
        source = BUILD / name
        saved[name] = sha(source)
        (output / "main-state" / name).write_bytes(source.read_bytes())
    write_json(output / "main-state.json", {
        "run_id": os.environ["GITHUB_RUN_ID"], "source_commit": SOURCE_HEAD,
        "files": saved, "main_console_sha256": sha(BUILD / "ci-console.log"),
        "primary_outcome": "failure", "primary_failed_modules": sorted(main_failures)})
    summary = {"schema": "continuation-boundary-collar-post-failure-diagnostics/v1",
               "run_id": os.environ["GITHUB_RUN_ID"], "source_commit": SOURCE_HEAD,
               "primary_outcome": "failure", "acceptance_candidate_created": False, "roots": []}

    def failed_modules():
        result = set(main_failures)
        console = BUILD / "diagnostic-console.log"
        if console.exists():
            result.update(m for m in re.findall(r"^FAILED ([A-Za-z0-9_.]+)$", console.read_text(), re.MULTILINE)
                          if m in nodes)
        for module in nodes:
            path = B.RECEIPTS / (module + ".json")
            if path.exists():
                receipt = json.loads(path.read_text())
                if (receipt.get("ciExecution", {}).get("GITHUB_RUN_ID") == os.environ["GITHUB_RUN_ID"]
                        and not (receipt.get("exit_code") == 0 and receipt.get("stable") is True
                                 and receipt.get("all_six_artifacts") is True)):
                    result.add(module)
        # A baseline memory attempt may have failed before an exact guarded
        # retry succeeded. Keep every failure marker in the saved provenance,
        # but block diagnostics only while its current receipt is not valid.
        # The unchanged validator checks the complete current inputs, outputs,
        # compiler recipe, source replay, logs, and retry envelope if present.
        return {module for module in result
                if not B.local_receipt_current(module, nodes[module], module in SPEC["targets"])}

    try:
        verify_exact_imports(B, nodes)
        roots = list(SPEC["targets"])
        require(len(roots) == len(set(roots)) == SPEC['target_count']
                and set(roots) == set(SPEC["targets"]),
                "Regularity diagnostic root inventory differs")
        for module in roots:
            guard()
            closure = B.closure([module])
            blocked = sorted(set(closure) & failed_modules())
            row = {"module": module, "blocked_by_failed_modules": blocked}
            summary["roots"].append(row)
            if blocked:
                row["status"] = "skipped-failed-import-closure"
            elif B.local_receipt_current(module, nodes[module], True):
                row["status"] = "already-current-strict"
            else:
                print("DIAGNOSTIC_STRICT_START " + module, flush=True)
                try:
                    code = B.run([module], 1, set(SPEC["targets"]))
                    row.update(status="strict-success" if code == 0 else "compiler-failure", exit_code=code)
                    if code == 0:
                        require(B.local_receipt_current(module, nodes[module], True),
                                "Diagnostic success has no exact strict receipt")
                except Exception as error:
                    row.update(status="diagnostic-error", error=repr(error))
                finally:
                    if (BUILD / "replay-status.json").exists():
                        (output / (module + ".status.json")).write_bytes((BUILD / "replay-status.json").read_bytes())
                    B.configure_source_replay(nodes)
                    restore_main_state()
                print("DIAGNOSTIC_STRICT_RESULT " + json.dumps(row, sort_keys=True), flush=True)
            write_json(output / "summary.json", summary)
    finally:
        B.configure_source_replay(nodes)
        restore_main_state()
        guard()
        write_json(output / "summary.json", summary)


if __name__ == "__main__":
    main()
