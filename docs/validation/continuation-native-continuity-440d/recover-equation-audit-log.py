#!/usr/bin/env python3
"""Recover one original Equation Audit log; byte recovery, not proof acceptance."""
import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

MODULE = "JainFirst.Unconditional.ContinuationEquationContinuity.Audit"
CI_BLOB = "e54aab6a61d786c96d0ea94301f92240e4296ae5"
CI_SHA256 = "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be"
MAX_METADATA = 64 * 1024 * 1024
MAX_JOB = 256 * 1024 * 1024
MAX_LINE = 16 * 1024 * 1024
MAX_MODULE = 64 * 1024 * 1024
STAMP = re.compile(rb"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d{7}Z ")
SHA256 = re.compile(r"[0-9a-f]{64}")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key: " + key)
        result[key] = value
    return result


def reject_constant(value):
    raise ValueError("non-JSON numeric constant: " + value)


def metadata(path):
    with Path(path).open("rb") as handle:
        raw = handle.read(MAX_METADATA + 1)
    require(len(raw) <= MAX_METADATA, "metadata exceeds 64 MiB: " + str(path))
    value = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object,
                       parse_constant=reject_constant)
    require(isinstance(value, dict), "metadata must be a JSON object")
    return value, digest(raw)


def command_header(command):
    require(isinstance(command, list) and bool(command),
            "receipt command must be a nonempty string array")
    require(all(isinstance(arg, str) and bool(arg)
                and not any(c in arg for c in "\r\n\0") for arg in command),
            "receipt command contains an invalid argument")
    return ("+ " + " ".join(command) + "\n").encode("utf-8")


def recover(job_log, checkpoint_path, strict_results_path):
    marker, marker_hash = metadata(checkpoint_path)
    results, results_hash = metadata(strict_results_path)
    inventory = marker.get("files_sha256")
    require(isinstance(inventory, dict), "checkpoint files_sha256 is absent")
    result_members = [p for p in inventory
                      if re.fullmatch(r"runs/[0-9]+/strict-results\.json", p)]
    require(len(result_members) == 1, "checkpoint must bind exactly one strict-results member")
    result_member = result_members[0]
    require(inventory[result_member] == results_hash,
            "original strict-results bytes do not match checkpoint inventory")
    records = results.get("records")
    require(isinstance(records, list) and all(isinstance(r, dict) for r in records),
            "strict-results records must be an array of objects")
    targets = [i for i, r in enumerate(records) if r.get("module") == MODULE]
    require(len(targets) == 1, "strict-results must contain exactly one Equation Audit record")
    index = targets[0]
    target = records[index]
    require(target.get("status") == "passed" and target.get("inputs_stable") is True
            and type(target.get("exit_code")) is int and target["exit_code"] == 0,
            "Equation Audit record does not report passed/stable/exit-zero")
    expected = target.get("log_sha256")
    require(isinstance(expected, str) and SHA256.fullmatch(expected),
            "Equation Audit log_sha256 is invalid")
    log_member = result_member.rsplit("/", 1)[0] + "/logs/" + MODULE + ".log"
    require(inventory.get(log_member) == expected,
            "Equation Audit receipt and checkpoint log hashes disagree")

    # ci.py writes records in invocation order; blocked records have no command.
    headers = {}
    for i, record in enumerate(records):
        if "command" in record:
            header = command_header(record["command"])
            require(header not in headers, "two receipt commands print the same header")
            headers[header] = i
    start = command_header(target.get("command"))
    later = [i for i, r in enumerate(records) if i > index and "command" in r]
    require(bool(later), "no later invoked receipt: final-command boundary is unsupported")
    next_index = later[0]
    end = command_header(records[next_index]["command"])

    job_hash = hashlib.sha256()
    total = lines = stamped = anchors = closed = interrupted = matched = 0
    candidate = None
    matched_body = None
    matched_bounds = None
    candidate_start = None
    mismatch_hashes = []
    with Path(job_log).open("rb") as handle:
        while True:
            raw = handle.readline(MAX_LINE + 1)
            if not raw:
                break
            require(len(raw) <= MAX_LINE, "job log physical line exceeds 16 MiB")
            total += len(raw)
            require(total <= MAX_JOB, "job log exceeds 256 MiB")
            lines += 1
            job_hash.update(raw)
            # Strip at most ONE observed GitHub prefix; preserve every other byte.
            stamp = STAMP.match(raw)
            line = raw[stamp.end():] if stamp else raw
            stamped += int(stamp is not None)
            if line == start:
                anchors += 1
                interrupted += int(candidate is not None)
                candidate = bytearray()
                candidate_start = lines
            elif candidate is not None and line == end:
                closed += 1
                candidate_hash = digest(candidate)
                if candidate_hash == expected:
                    matched += 1
                    if matched == 1:
                        matched_body = bytes(candidate)
                        matched_bounds = [candidate_start, lines]
                elif len(mismatch_hashes) < 8:
                    mismatch_hashes.append(candidate_hash)
                candidate = None
            elif candidate is not None and line in headers:
                # A different recorded invocation is not part of this module log.
                interrupted += 1
                candidate = None
            elif candidate is not None:
                require(len(candidate) + len(line) <= MAX_MODULE,
                        "candidate Equation Audit log exceeds 64 MiB")
                candidate.extend(line)
    require(matched == 1,
            "no unique exact log block: matching=" + str(matched)
            + ", target_headers=" + str(anchors) + ", closed_blocks=" + str(closed)
            + ", interrupted_blocks=" + str(interrupted)
            + ", unterminated_block=" + str(candidate is not None)
            + ", mismatching_block_sha256=" + ",".join(mismatch_hashes)
            + "; no normalized or partial transcript is accepted")
    receipt = {
        "schema": "continuation-equation-audit-log-recovery-440d/v1",
        "proof_acceptance": "not-assessed",
        "scope": "original-module-log-byte-recovery-only",
        "module": MODULE,
        "ci_py": {"git_blob": CI_BLOB, "sha256": CI_SHA256},
        "checkpoint_sha256": marker_hash,
        "strict_results_sha256": results_hash,
        "strict_results_member": result_member,
        "log_member": log_member,
        "log_sha256": expected,
        "log_bytes": len(matched_body),
        "job_log": {"sha256": job_hash.hexdigest(), "bytes": total,
                    "physical_lines": lines, "timestamped_lines": stamped,
                    "unprefixed_lines": lines - stamped},
        "boundary": {"record_index": index, "next_record_index": next_index,
                     "next_module": records[next_index].get("module"),
                     "command": target["command"],
                     "next_command": records[next_index]["command"],
                     "header_lines_one_based": matched_bounds,
                     "matching_blocks": matched, "target_headers": anchors,
                     "closed_blocks": closed, "interrupted_blocks": interrupted,
                     "unterminated_block": candidate is not None,
                     "mismatching_block_sha256_first_eight": mismatch_hashes},
        "framing": "remove one YYYY-MM-DDTHH:MM:SS.fffffffZ space prefix per physical line",
        "provenance_limit": "Caller must bind these original inputs to the accepted producer. "
                            "This helper does not assess producer provenance or audit semantics.",
    }
    return matched_body, receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--job-log", required=True)
    parser.add_argument("--checkpoint", required=True)
    parser.add_argument("--strict-results", required=True)
    parser.add_argument("--output", required=True,
                        help="new file; existing paths are never overwritten")
    args = parser.parse_args()
    try:
        body, receipt = recover(args.job_log, args.checkpoint, args.strict_results)
        with Path(args.output).open("xb") as handle:
            handle.write(body)
        print(json.dumps(receipt, sort_keys=True, indent=2))
    except (ValueError, OSError) as error:
        print("Equation Audit log recovery failed: " + str(error), file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
