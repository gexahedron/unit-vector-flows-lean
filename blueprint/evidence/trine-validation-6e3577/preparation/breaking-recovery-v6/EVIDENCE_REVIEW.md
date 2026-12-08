# Additive recovery evidence review

This separately named checker reviews compiler evidence for the original
same-profile index-two-breaking source. It does not modify or reinterpret the
frozen original checkers and does not promote a blueprint node. A successful
report must still be combined with independent mathematical and original-contract
source review. Selection and breaking remain separate acceptance obligations.

## Immutable inputs

The checker loads its sibling `review_trine_breaking_evidence.py` only after
verifying SHA256 `fb06a13997183c6103a4d1e7c0a41b8000f08d2c5f8affd4bc15ca3cd62e745c`.
It also verifies the unchanged common reviewer
`review_trine_evidence.py` at
`bb2579da7b18a9607591b157ee6dbe03d0dc497a012c8899df792f3ca2b38a44`.

The original source is `46f2574f762ab1a9e8383428955e9bc66b640f3f`;
the exact retained-selection comparison base is
`49007d9d917813ecb02bab076f95806765472c1f`. The fixed profile preserves the
manifest, five owned source roots, six inherited-selection source entries,
sixteen required public audit heads, compiler/configuration ABI, exact compiler
commands, thirty owned output parts, actual import/companion census, recursive
axiom restrictions, input stability, and the independent expanded Check last.
The original 1,115-byte plan/scope block and 6,267-byte proof-validation block
are copied unchanged; the profile records their independent SHA256 digests.

Use the mandatory compiler-applicable source map at
`execution/equation-attempt-one/compiler-source-map.json`, Git blob
`6c39ccd1895039f211942cc36be870e7f5cdceac`, SHA256
`512886c560ac28e602f11fefe9a999db23e278fc7abb1065dd23df2416b176f0`.
It preserves all 2,225 Lean entries from the independently reviewed citation
inventory. The original 2,313-entry citation map, SHA256
`a008fbdb350df84efd7a9af3ae4568f22355b42356e1e4a76c8841ad5adb8343`,
remains unchanged. Its 88 non-Lean documents are outside the compiler census;
the earlier explicit projection review records this distinction. The projection
is fixed before opening evidence and is never selected by matching archive data.

## Independent external context

Supply a JSON object with schema
`trine-breaking-recovery-external-context/v1`. It is a trusted review input:
the checker validates consistency, but does not itself contact GitHub or provide
a cryptographic signature for the reviewer's authentication.

Populate these fields from independent GitHub reads and the complete actual job
log, never from a self-reported evidence archive:

- `repository` and `source_commit`: the fixed repository and original proof pin.
- `authentication`: `source` is
  `independent-github-api-and-completed-job-log`; `archive_fields_used_as_authority`
  is false.
- `run`: the raw successful run-attempt API object, including exact ID, attempt,
  head, repository/head repository, branch, workflow path and event.
- `job`: the raw exact successful `recover` job API object, including run/attempt,
  head, ordered named steps and their conclusions. Final-step UTC start/end
  times are required.
- `execution`: independently verified actual `control_commit`, `event_commit`,
  `pull_request`, `workflow_ref`, `workflow_blob`, `workflow_sha256`,
  `helper_blob` and `helper_sha256`. Read the actual workflow/helper bytes at
  the logged executed control and verify the fixed reviewed object identities.
- `job_log`: `job_id`, `run_id`, `run_attempt`, complete decoded UTF-8
  `bytes` and `sha256`. Pass those unchanged bytes separately through
  `--job-log`; do not construct this input from archive receipts.
- `artifacts.evidence` and `artifacts.checkpoint`: their raw API metadata,
  including ID, name, size, digest, expiry and workflow-run identity. The
  proof-evidence ZIP and approximately 3GB portable checkpoint are distinct.
- `bootstrap`: either `kind: actions-cache` with the actual `matched_key`
  observed in the cache restoration log, or `kind: reviewed-portable-checkpoint`
  with the independently authenticated pinned producer `run`, `job`, and
  `artifact` API objects.

The archive's original `producer.checkpoint_pin` remains fallback configuration.
Actual recovery restore provenance comes from the nested bootstrap receipt,
actual cache log where applicable, and the independent context. Cache reuse is
dependency progress and carries no proof acceptance.

## Final gate and archive boundary

The complete run and exact job must have succeeded. All required named steps
must have completed successfully in order. The checker binds the unique final
result to the exact final command group and independently authenticated API
final-step time window; echoed shell text and earlier arbitrary compiler stdout
cannot supply that record. The final result must have no failure reasons and
must identify both actual upload IDs and digests. The action outputs bare lowercase
SHA256 hex; API artifact metadata uses the separate `sha256:` prefix. The checker
validates that exact representation difference rather than equating their strings.

The producer writes `final.json` after uploads. This checker does not require or
trust a claimed copy inside the ZIP. It rejects that incompatible layout and
uses the authenticated post-upload job output instead. Nested identity,
self-test, phase, borrowed-link and quiescence receipts must match the actual
execution and fixed helper/workflow. Interrupted, timed-out, orphaned or
unquiescent phases fail closed. V6 phase and quiescence receipts bind the exact
pre-tag PID/start-time baseline. Every denied-read diagnostic must follow the
reviewed identity classifier; a new live unreadable process cannot enter a
positive receipt. The checker verifies UID metadata, capture time and exact
baseline equality without signalling or inspecting any process itself.

The inherited archive reader verifies complete inventory, hashes, sizes,
duplicate paths, unsafe paths and symlinks, with a 512MiB uncompressed evidence
bound. The external evidence ZIP size is bounded separately. The portable
checkpoint is never sent to this evidence reader or downloaded by this checker.

## Review and synthetic tests

```bash
python3 review_trine_breaking_recovery_evidence.py evidence.zip \
  --context independent-context.json \
  --job-log actual-complete-job.log \
  --upstream-sources execution/equation-attempt-one/compiler-source-map.json \
  --output recovery-evidence-review.json
```

The separately supplied test module uses synthetic receipts and does not run
Lean. Place the exact reviewed helper at `fixtures/recovery-supervisor.py` and
the exact reviewed workflow at `fixtures/recovery-workflow.yml`, alongside the
new checker/tests and two unchanged frozen checkers. Missing or changed fixtures
fail; they are not silently skipped.

```bash
python3 -m unittest -v test_trine_breaking_recovery_evidence.py
```

Test-source construction and readback do not establish test success. Record
hosted execution only after the exact test/control sources and actual successful
job log have been authenticated. Initial invalid-workflow and failed process-test
launches remain separate historical observations, without compiler acceptance.
