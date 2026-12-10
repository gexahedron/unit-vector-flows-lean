# Equation Audit original-log recovery: author review

## Scope and exact code

This is an offline byte-recovery helper for the existing fresh producer packet. It does not change the receiver, the 110-root plan, Lean source, any workflow, or any branch. It does not decide proof acceptance or the semantics of the Equation Audit.

Proposed repository path: `docs/validation/continuation-native-continuity-440d/recover-equation-audit-log.py`.

- Git blob: `5a70b95b669bdf709310566d0b069a786d0c8630`
- UTF-8 bytes: 9180
- SHA-256: `f75a2a5f8d5bf14b00f19905e8cc6c53788f476a457b742035b5828b09e84fd9`
- Created as an immutable Git blob and fetched back byte-for-byte.

No actual successful fresh producer packet has been supplied to this helper. The checks below are synthetic only.

## Source-defined reconstruction

The inspected `tools/lean/ci.py` is exactly Git blob `e54aab6a61d786c96d0ea94301f92240e4296ae5`, 29604 bytes, SHA-256 `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be`. These identities were independently recomputed from the complete fetched source.

Its `run_logged` prints `"+ " + " ".join(map(str, command))` with a final LF immediately before starting a command. For each text line received from that command, it writes and flushes the line to the original module log, then prints and flushes the same line with `end=""`. The fresh driver forwards those lines through the same routine. The strict loop invokes modules sequentially and appends records in that order. Blocked records have no command.

The helper fixes the target to `JainFirst.Unconditional.ContinuationEquationContinuity.Audit`. It uses the target's original `record.command`, which is the gate invocation actually passed to `run_logged`. It does not substitute `compiler_command`, which names the underlying real compiler. The end boundary is the first later original record containing a command; blocked records are skipped. The two boundary lines are excluded from the recovered module body.

Before scanning the job log, the helper:

1. Hashes the original strict-results bytes and joins them to the unique `runs/<digits>/strict-results.json` checkpoint inventory entry.
2. Selects the unique target record and requires its original passed/stable/exit-zero result.
3. Requires the target's valid `log_sha256` to equal the inventory entry at `runs/<same digits>/logs/JainFirst.Unconditional.ContinuationEquationContinuity.Audit.log`.
4. Constructs command headers exactly as the pinned source prints them and rejects duplicate printed headers among the receipt's invoked records.

The whole job file is then scanned in binary mode. Exactly one matching prefix of the form `YYYY-MM-DDTHH:MM:SS.fffffffZ ` is removed from each physical line. All other bytes remain unchanged, including blank lines, CR, LF, UTF-8 bytes, and unprefixed continuation lines. There is no whitespace stripping, Unicode normalization, audit-marker selection, JSON parsing of Lean output, or newline repair.

The seven-fractional-digit UTC prefix with one following space was supplied by root from the retained seventh producer job log, Git blob `058ec1cd9866319d41ac6fdef23faf12d65bf413` (209,418 bytes). Root also reported unprefixed multiline action metadata. That run did not reach fresh checking; this is observed general GitHub framing, not a tested actual fresh gate block.

Exactly one complete candidate must hash to both original bindings. Two matching occurrences are rejected. Other candidate occurrences and mismatches remain counted in the output receipt. Encountering a different recorded invocation inside a candidate invalidates that candidate. The complete original job-log SHA-256, byte count, physical line counts, target record index, next record index/module/commands, and one-based boundary line numbers are retained in the recovery receipt.

## Invocation and input responsibility

```sh
python3 recover-equation-audit-log.py \
  --job-log original-complete-producer-job.log \
  --checkpoint original-checkpoint.json \
  --strict-results original-strict-results.json \
  --output recovered-equation-audit.log \
  > equation-audit-log-recovery.json
```

The output path must not already exist. The helper creates it only after the complete scan establishes the unique exact match. Successful stdout is a JSON content-recovery receipt with `proof_acceptance: "not-assessed"`. Invalid metadata, ambiguity, unsupported framing, content mismatch, or I/O failure returns exit status 2 and a useful stderr reason.

The caller remains responsible for the already established original producer/run/artifact bindings and prior receiver checks. Hashes of both input metadata files and the whole supplied job log make that external join explicit. This helper creates no GitHub consumer identity and makes no blanket cache or mathematical acceptance claim. Audit counts, names, kinds, closed types, private/generated origins, and axiom closure must be reviewed separately from the exact recovered original log.

## Explicit limitations and bounds

The helper supports the pinned source's between-invocation boundary. It fails if the target is the final invoked receipt, if no exact later command header is present, or if an unterminated module line has been joined to the next command. It does not invent an end-of-step delimiter.

Only the observed timestamp grammar is removed. Other timestamp precisions, GitHub truncation/normalization, an unprefixed payload line indistinguishable from timestamp framing, or any rewritten bytes must still produce the exact original digest; otherwise recovery fails. There is no approximate transcript fallback.

Each original JSON metadata file is limited to 64 MiB; the full job log to 256 MiB; a physical job line to 16 MiB; and each candidate module body to 64 MiB. These are explicit local transport limits, not new proof-acceptance requirements. The helper streams the job and keeps bounded candidate bytes. It does not download artifacts or invoke any compiler.

JSON metadata is parsed by Python's standard library, rejecting duplicate keys and non-JSON numeric constants. Python integer tokens remain exact. Lean audit lines are never parsed here, so their fingerprints and original spelling remain untouched.

## Executed checks

One inline Python 3.12.16 session exercised the helper itself and its CLI. No test framework, CI, or additional source file was introduced. The inline check source was 5,074 bytes with SHA-256 `35f8cb3a2ba665f97753cedfb5bd77aad105457295331eef8f55deaf8c89fafb`. The fixture used four original records: an earlier invocation, the target, a blocked non-invocation, and the next invocation. Its module body contained UTF-8, an empty LF line, a CRLF line, an unprefixed continuation, and a literal timestamp prefix beneath the outer GitHub prefix.

The complete executed stdout below is 1292 bytes including its final LF, SHA-256 `fba872e9e7021aae243fb7582d0a1a14c25d0eee65a6d6014215fbd5955c451c`. Exit status was 0. It records both positive byte checks and the bounded negative cases; actual fresh producer framing remains untested.

```json
{
  "actual_fresh_producer_framing": "not-yet-available",
  "checks": [
    "PASS exact bytes: UTF-8, empty LF, CRLF, unprefixed continuation, nested literal timestamp; skipped blocked record",
    "PASS CLI exact write and refusal to overwrite",
    "PASS rejection: body byte changed",
    "PASS rejection: two complete matching blocks",
    "PASS rejection: strict-results raw bytes differ from checkpoint",
    "PASS rejection: receipt/inventory log digest disagreement",
    "PASS rejection: unsupported six-digit timestamp framing",
    "PASS rejection: no later invoked receipt",
    "PASS rejection: missing next-command boundary",
    "PASS rejection: intervening wrong recorded command"
  ],
  "code_sha256": "f75a2a5f8d5bf14b00f19905e8cc6c53788f476a457b742035b5828b09e84fd9",
  "fixture": {
    "body_bytes": 117,
    "body_sha256": "0889a752dd103c3dc5e0c11e7d61ca77675f6fd4098552005acaadd6bba16a7c",
    "checkpoint_sha256": "011a9aaa393a7956ff41f34e442405a65d465890b34d446dc35cbb9224eeceba",
    "job_bytes": 869,
    "job_sha256": "fab56056f8d6d4caff9f8020974c16afc36e68dfe956cb57b65efb427da32cce",
    "strict_results_sha256": "c8949723cd85149aaaf5441c31203532618ceefbf6e834f322d35f7d7c0b9193"
  },
  "python_version": "3.12.16",
  "result": "PASS",
  "synthetic_only": true
}
```

This review records prepared tooling and synthetic execution only. No original Equation Audit evidence was reconstructed or accepted, and no ref was changed.
