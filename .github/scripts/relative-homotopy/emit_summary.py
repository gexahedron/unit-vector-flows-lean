"""Emit bounded diagnostic metadata; this never grants proof acceptance."""
import json
import os
from ci_common import BUILD, SPEC, SOURCE_HEAD, guard, sha, write_json

def main():
    guard()
    from diagnose_failed_roots import restore_main_state
    restore_main_state()
    candidate = BUILD / "relative-homotopy-acceptance-candidate.json"
    summary = {"schema": "relative-homotopy-bounded-diagnostics/v1",
               "run_id": os.environ["GITHUB_RUN_ID"],
               "proof_source_commit": SOURCE_HEAD,
               "candidate_exists": candidate.is_file(),
               "validation_mode": SPEC["validation_mode"],
               "diagnostic_result_exists": (BUILD / "relative-homotopy-diagnostic-result.json").is_file(),
               "independent_review_required": True, "targets": []}
    budget = 64000
    for module in SPEC["targets"]:
        receipt = BUILD / "receipts" / (module + ".json")
        log = BUILD / "logs" / (module + ".log")
        row = {"module": module, "receipt_present": receipt.is_file(),
               "log_present": log.is_file()}
        if receipt.is_file():
            data = json.loads(receipt.read_text())
            row.update(receipt_sha256=sha(receipt), exit_code=data.get("exit_code"),
                       stable=data.get("stable"), strict=data.get("warningAsError"),
                       current_run=data.get("ciExecution", {}).get("GITHUB_RUN_ID") == os.environ["GITHUB_RUN_ID"],
                       output_parts=len(data.get("artifacts", {})),
                       all_six_artifacts=data.get("all_six_artifacts"))
        if log.is_file():
            row.update(log_sha256=sha(log), log_bytes=log.stat().st_size)
            if row.get("current_run") and row.get("exit_code") != 0 and budget > 0:
                raw = log.read_bytes()
                limit = min(12000, budget)
                first = min(len(raw), (limit + 1) // 2)
                last = min(len(raw) - first, limit - first)
                row["diagnostic_head"] = raw[:first].decode(errors="ignore")
                row["diagnostic_tail"] = raw[-last:].decode(errors="ignore") if last else ""
                row["diagnostic_excerpt_bytes"] = first + last
                row["diagnostic_excerpt_truncated"] = len(raw) > first + last
                budget -= first + last
        summary["targets"].append(row)
        print("RELATIVE_HOMOTOPY_ROOT " + json.dumps(row, sort_keys=True), flush=True)
    audit = BUILD / "audit-summary.json"
    if audit.is_file():
        summary["audit_summary"] = json.loads(audit.read_text())
        print("RELATIVE_HOMOTOPY_AUDIT " + json.dumps(summary["audit_summary"], sort_keys=True), flush=True)
    status = BUILD / "replay-status.json"
    if status.is_file():
        state = json.loads(status.read_text())
        summary["queue"] = {key: state.get(key) for key in
            ("total", "done", "pending", "running", "failed", "strict_roots_done")}
    write_json(BUILD / "bounded-summary.json", summary)
    print("RELATIVE_HOMOTOPY_DIAGNOSTIC_SUMMARY " +
          json.dumps({key: value for key, value in summary.items() if key != "targets"},
                     sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
