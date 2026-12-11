The batch checker is `verify_batch_success.py`; the original `verify_compact_success.py` is unchanged. The new checker reads actual ZIP member names and original absolute receipt paths, using each archived round binding. It does not rewrite receipts or run Lean/Lake/network/cache restoration.

For launched run48567373167/a1, the reviewed initial event is `d3f10a9b12f9b9e7b6347babf1a33c2dfcab2519`; initial proof source is `2f7187a1825d7c1b7873320e54c588c0022dcfb8`. A later repaired round has a different source-control data commit and source SHA, while its initial executed controller identity stays `d3f10a9b...`.

The actual bootstrap is independently verified in `batch-run48567373167-bootstrap-review.json`, including its parent-fetched provider metadata snapshot. Its ZIP is10,538,156bytes, artifact16415974143, SHA256 `f35e9b9eb86595d87621b7efe8010b5cba0ca2c2def2dabaadc797516e527434`. The independently reconciled inventory SHA256 is `86e8d28aa851ca279c324638259cbd89f1e51222144b5d9ced4b31ee28530747`.

Bootstrap-only invocation:

```
python3 verify_batch_success.py \
  --bootstrap /private/tmp/jain-pr262-reviews/run48567373167-bootstrap.zip \
  --bootstrap-sha256 f35e9b9eb86595d87621b7efe8010b5cba0ca2c2def2dabaadc797516e527434 \
  --bootstrap-only --run-id 48567373167 --attempt 1 \
  --initial-event-commit d3f10a9b12f9b9e7b6347babf1a33c2dfcab2519 \
  --source-commit 2f7187a1825d7c1b7873320e54c588c0022dcfb8 \
  --output /private/tmp/jain-pr262-reviews/evidence/batch-bootstrap-result.json
```

For a successful compiler round, remove `--bootstrap-only`, add `--round PATH --round-sha256 PROVIDER_SHA` for **every** round1throughN in order, and pass the exact target proof SHA as `--source-commit`. This authenticates the complete preceding binding chain as well as the successful target. At most four round archives are accepted. Root supplies provider-authenticated ZIP hashes and independently checks the repository/run/attempt/workflow/head/event/artifact metadata. The checker verifies those expected ZIP hashes, immutable Git objects and all archived data/source/receipt bindings.

For diagnostic review of an unaccepted failed target round, add `--feedback-only`. This mode is mutually exclusive with final-status acceptance and reports `successful_fresh_round = null` and mathematical acceptance `none`. It verifies the complete bootstrap/control/source/export chain and every recorded native probe and completed common plan/log/summary chain, while preserving all failed/blocked statuses. It cannot turn a failed target into success. Actual round1 passed this feedback reconciliation, and the same archive was separately rejected by the normal success path with exit1 (`batch-round01-success-path-rejection.json`).

Before final evidence acceptance, also supply `--status PATH --status-sha256 PROVIDER_SHA --require-final`. Without final status the successful compiler/Audit round is reviewed provisionally; the report says final status has not been checked. Final-status verification binds each recorded round/result to the previously checked artifact, the final guard to the actual successful round, and the final one-time pack supervisor/log/status to the same source. The large checkpoint itself is not downloaded or locally rehashed.

The successful path requires all13fresh roots, all78owned six-facet native outputs, all13log hashes and exact compiler/gate commands,70public types,6expanded bodies, twelve complete actual-origin inventories including named private/generated declarations, recursive std3 axioms, every count/fingerprint, and all full inherited/imported fingerprints. It preserves exact guard/control/round-binding/strict/inherited bytes and the complete imported-fingerprint map under a new `batch-run-RUN-round-NN/` review directory. Public types and definition bodies remain in the JSON report for independent mathematical review. External imported bytes were rehashed by the unchanged authenticated original helper on the runner; the local check reconciles their raw receipts and provenance without claiming local external-binary rehashing.

Eleven lightweight checks pass in `test_batch_success_checker.py`, including actual launched source/control and public/body inventory, source-snapshot tampering, frozen Audit/donor/config/manifest/nonowned records, unlisted/deleted imports, raw Git-blob whitespace identity, unsafe/duplicate ZIP members and preservation of the original checker. The actual bootstrap was also tested through the new bootstrap-only mode. These checks do not substitute for the real successful-round artifact.

The earlier f9 failed run48559693022/a1 is independently reconciled in `failed-run48559693022-independent-reconciliation.json`:9incremental passes, `ExactConjugacy` failed, `NativeCount`/`RetainedComparison` blocked, no fresh Audit. Its preserved status provider record16412899647 matches SHA256 `22a8fd8ed52786cb953af1313145fdcd4fc2d4d879318b1bc9a9de4d171d4630`; it remains unaccepted progress.
