# Exact import-facet join auditor: source and executed synthetic review

Status: transport/receipt diagnostics only. No actual sixth-run receipt has been inspected by this tool. No mathematical or cache-admission acceptance is asserted.

## Immutable scope

The producer source interpretation is pinned to candidate `d96f50ea89b6ca27d04ab234fdf81bcfe17abf34` (tree `669d61a15a4182b4d8e9d15d7e9c7e393ad47cfe`). The actual final producer integration/run/artifact must still be supplied through independently reviewed original receiver inputs. Source-map fixture material from earlier runs is not used.

| Source or deliverable | Git blob | SHA-256 |
| --- | --- | --- |
| tools/lean/ci.py | e54aab6a61d786c96d0ea94301f92240e4296ae5 | 8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be |
| tools/lean/lean_gate.py | 6ca3bf0ddf9629f721a4c1c494534d33da641d4b | 83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e |
| Reviewed receive-hosted-checkpoint-v2.py | a5ed2e83cc814538c9e3d9228a87deb4ff95a7ff | 963eac162777b8fa7af381b612fde3d1546cfce7edc5b3bbdd6b546059420162 |
| audit-import-facets.py | 7e3b0a27d5efe9737eff31e224b764ff89a0e95f | 5d5f3f7868214f4dd134bfc1a1363b683d0063fe414f50fbb86d14a037619b07 |
| test-import-facets.py | 7c7e729d6b7214d6fe37fde5cd1c5d61287a12e6 | 9479891cb6b6e2d234829467d40e60041cc399ba45fa032b4bc823fb46b39304 |
| import-facet-synthetic-checks.json | a9f34108499bc7fb4c58ad946e429285f35af9e0 | cea343877c4c9387893a15a065bf913082e33af0a599015b832b0b969526ee0b |

Both producer sources were fetched from that exact candidate and independently hashed. Both new executable/test blobs were created in bounded requests and fetched back byte-for-byte; their executor file hashes match the Git-backed texts. No branch, workflow or Lean source was changed.

The original static v5 document is blob `51243dd16b9d951fbbd10f75db16c7d8b989f610`, SHA-256 `b87db04ef60764cc5d023cf5637cc70e530f7be74523e6c85378b367b957f5c9`, read only for task context. The auditor uses the final receiver's original pins, not a hardcoded historical source map. It requires the exact 110 roots present in those pins.

## Existing requirements, without an added acceptance policy

The governing AGENTS.md at this candidate is blob `e3eea0585ed8d7980872d63438d6e1a58bc98fac`, SHA-256 `403ef4f2862ac2d094e7c4c25f04362bfad9e77d5cf5fd17ffbbfd17b814defc`. Its build/cache section requires the common isolated-checkout workflow, unchanged pinned controllers except through separate review, fresh owned-root checks, exhaustive axiom audits, and independent original-contract/evidence review. Cache reuse and compiler receipts alone do not grant mathematical acceptance.

The referenced docs/build-cache.md is blob `062e929ef638f7601ca8d41121fd274e5a747a66`, SHA-256 `8c0a36414b9ef7318eab3f20785a619ff4c2765748c0188568eaabaf5104d7b0`. It assigns source/import recipes to Lake, describes compiler/platform/configuration ABI separation, requires current recipes and fresh owned/audit checks when using seeds, retains imported-artifact provenance and independent review, and explicitly uses the official mathlib cache in hosted CI. It does not specify a universal new source-to-CAS ledger for every Mathlib or toolchain companion. The contribution README (blob `0ca2bfe35212d4e304a6d1e9c82843fc6f1e9afc`) distinguishes declared scope from exhaustive-audit and mathematical-action acceptance.

No already accepted exact-path ledger for the not-yet-completed sixth run was identified. Earlier contribution ledgers have different original paths or binary hashes and cannot be treated as a blanket match. This is an evidentiary limit for independent review, not a new user approval/build gate. The program emits `proof_acceptance: not-assessed` and `additional_acceptance_policy: none` in every produced report.

## Input identity and bounds

The CLI reads an existing reviewed receiver output directory. It does not fetch artifacts, unpack archives, invoke Lean, inspect the current machine's old producer paths, or change original metadata.

It reads receiver-report.json, expected-pins.json, checkpoint.json, and the original plan, strict-results, strict-inherited and summary under the one original runs/<id> prefix. Each selected metadata body's exact SHA-256 and byte count must match the original receiver export map; run metadata must also match the original checkpoint inventory. Producer identity and final reported fresh-pass scope are checked against the original pins. These checks join the bytes already authenticated by reception; they do not authenticate the receiver execution by themselves.

The independent source/control/receiver review remains a prerequisite to interpreting these input bytes. The report records hashes of the actual inputs it read. No original receipt or body is rewritten. Integer metadata values use Python's arbitrary-precision integers; decimal metadata values use Decimal. The semantic Lean audit and its number-token/fingerprint comparisons remain separate and untouched.

Bounds are 64 MiB per JSON input, 256 MiB aggregate metadata, 300,000 inventory/inherited entries, 250,000 import entries, 8,192 characters per producer path, one MiB for optional external-root context and 256 MiB for a generated report. The output is created exclusively; existing files are never replaced. There are no third-party dependencies.

## Exact source-defined producer path recovery

Every one of the 110 records must be a successful stable source/compiler-bound record. The producer repository P is recovered from its complete final compiler-command source argument by removing that module's full JainFirst/... .lean suffix. The fresh root F is recovered independently from the exact -o and -i arguments and must agree for every record.

For this pinned default-state workflow, F must equal P/.lean-ci/runs/<original checkpoint id>/strict. All records must agree on P, F, real compiler and gate. The compiler command is checked against the actual nine-argument list in ci.py, including strict warnings, one thread, memory flag and the exact source/-o/-i positions. The gate command must preserve every compiler argument after argv[0], and its path must be the source-defined P/.lean-ci/toolchains/<identity ABI>/bin/lean. The pinned gate forwards the same arguments to JAIN_REAL_LEAN and adds resource flags. The report does not pretend that a separate runtime gate-body hash was serialized.

All original producer paths are compared as absolute canonical POSIX strings. The audit never resolves them against the receiver's filesystem. Traversal, repeated slash, backslash, control-character and other unexpected aliases are rejected as structural inputs or retained as unresolved import entries.

## Join rules

All 660 expected output paths are constructed from all 110 passed records and their six exact output keys. Every output carries its original checkpoint path/hash comparison even if no later record imports it. Imports are not assumed to contain six siblings: ci.py's dependency_artifacts records every existing module.* sibling of a reported .olean, including bookkeeping files.

For every imports_sha256 entry, the report preserves consumer, original record index, full original path and recorded hash. Classification follows exact dictionary membership:

1. **Fresh planned output:** the full path must equal one constructed fresh output, the producing passed record must precede the consumer record, and the import hash must equal the output hash and original inventory hash. A fresh/borrowed overlap is unresolved.
2. **Borrowed project input:** the full path must equal one strict-inherited.borrowed target under F. If its exact relative path is t, the original source must be exactly P/.lake/build/lib/lean/t, and the import hash must equal the recorded borrowed hash. The full parent and filename are checked against every planned module.* family. Similarly named modules and nested module directories are not conflated.
3. **External rooted input:** the path must fall under exactly one explicit nonoverlapping root context. The real compiler's lib/lean and the source-defined gate-overlay lib/lean roots are derived from the original tuple with explicit limited attribution. Optional extra package/toolchain contexts carry caller-supplied qualification text and evidence references, clearly marked as not validated by this audit. Project JainFirst paths under such an external context remain unresolved.
4. **Unresolved:** aliases, hash mismatches, wrong order, wrong original source, unregistered fresh paths, project bypasses, overlapping roots and unmatched paths stay visible with specific reason codes. No basename lookup, suffix-only reassignment or digest search is used.

Original borrowed records are also reported in full, including ones no current receipt directly imports. Structural problems in those records remain visible. ci.py removes borrowed links after fresh checks; pack also excludes nonplanned strict paths. Their absence from the checkpoint is normal. A same-digest cache entry could establish only byte presence and is not used to infer a module/source identity.

## External-root context is attributed information

The optional --external-roots file has only a roots list. Each entry has exactly root, kind, qualification and evidence_ref. kind is toolchain or package; root is an explicit canonical absolute producer root, not a receiver path. No accepted flag or admission decision exists. For example, a reviewer can supply the exact original locked package build root with the already reviewed workflow/lock evidence in qualification/evidence_ref; the program carries that attribution forward and binds the entire context file by SHA-256.

No generic package root is guessed. Without a supplied exact package context, the corresponding path remains unresolved. That records the completeness of this diagnostic mapping; it does not invent a new per-package recompilation requirement.

## Executed checks

The complete original execution outputs and source hashes are in import-facet-synthetic-checks.json. Eleven small synthetic groups passed in Python 3.12.16. They cover a complete 110/660 fixture, exact original byte joins, bookkeeping companions, incorrect fresh/import/inventory hashes, predecessor order, unrelated paths with identical hashes and basenames, exact borrowed source paths, full planned-family exclusion, fresh/borrowed overlap, project bypasses, unsafe aliases, external-root ambiguity, incomplete scope/facets, compiler/gate mutations, exact UInt64 and negative integers, Decimal values, duplicate JSON keys, and exclusive output creation.

The first execution had one failed assertion: a zero-valued Counter category was omitted from the report. The final version emits all four classification counts explicitly. The full initial output is retained, and the one-expression source correction is recorded. It changed presentation only; no join condition was weakened. The passing suite deliberately triggers the existing-output error once; that stderr line is expected and preserved.

These are synthetic tool checks, not a Lean compilation, artifact receipt, producer run or action acceptance.

## Invocation and interpretation

```sh
python3 audit-import-facets.py \
  --received /path/to/original-receiver-output \
  --output /path/to/new-import-facet-joins.json
```

Add --external-roots /path/to/reviewed-root-context.json only when the exact original root attribution is available. The output's input hashes, producer tuple, all 660 fresh output joins, complete borrowed map, every import classification and reason, and per-record entry indices are reviewable.

Exit 0 means a diagnostic report was written. It can include unresolved rows and never means proof acceptance. Exit 2 means malformed/unbound prerequisite metadata, bounds, command/layout/scope inconsistency or an I/O error prevented a report. Within a produced report, structural_join_status distinguishes consistent joins from unresolved relationships; provenance limitations remain separately explicit.

Actual completed-receipt reconciliation, the existing recursive axiom audit and original-action/evidence review remain pending. This tool introduces no new workflow, producer run, branch update, cache acceptance mechanism or external message.
