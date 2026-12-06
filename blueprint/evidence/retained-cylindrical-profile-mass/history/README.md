# Compact historical profile-mass evidence

This directory records **historical failures and partial successes only**. It is not final six-root proof acceptance. Both recorded provider runs ended in failure and both original manifests have `candidate_complete: false`.

| Run | Immutable proof | Actual owned results retained |
| --- | --- | --- |
| 47657528448 | 95de826322871c2fa10272926c538494e316ab72 | Original core: strict, stable exit 1; 72 inaccessible-identifier diagnostics from the two section-level selection binder notation expansions; no output artifacts. |
| 47661730222 | 5178365d794227a56fdb22f372ff243a51d2a03e | Core, Weights and original Audit: strict, stable exit 0; Unconditional: strict, stable exit 1 at projection quotation prechecks; no output artifacts for the failed module. |

The original run 5 audit observes 105 declarations, including 85 private declarations and six required public theorem heads across two implementation origins. Its recorded recursive axioms are only `propext`, `Classical.choice` and `Quot.sound`. The complete raw audit log is retained. The supplemental audit of two origins and eleven public heads, and complete six-root acceptance, are not established by this historical package.

## Retained bytes and verification

`runs/` contains the exact five module receipt/log pairs and raw provider run/artifact JSON. Each exact original `manifest.json` is retained as deterministic gzip with mtime 0; `index.json` records its raw and compressed byte lengths and SHA-256 values. The selected-member inventories identify every original manifest entry used here.

At staging, each full original ZIP was SHA-256 checked against the raw provider artifact digest, byte length, run ID and reviewed metadata hashes. Every retained ZIP member was independently rehashed and length-checked against its original manifest entry. Owned sources were also compared byte-for-byte with their immutable Git source commit. All eighteen successful output parts from run 5 were rehashed against both the ZIP manifest and the exact compiler receipt; only those observed hashes are retained. The output bytes and full ZIPs are deliberately omitted.

`owned-sources/` stores eight unique source snapshots for the two six-source manifests. Four unchanged source files are shared between the runs; `index.json` gives the mapping. The old core failure already repeated in run 5's receipt-history subtree is not copied a second time.

`source-reviews/` preserves both dated source-repair reviews, patches, the original and intermediate source maps, and the final reviewed projection map. The intermediate map is retained once. Their `SOURCE_REVIEW_PASS` status is source review, not compiler acceptance. The patches preserve theorem contracts and repair notation elaboration; the reviewed current projection sources still require the separately accepted final run.

`workflows/remaining`, `workflows/repair` and `workflows/projection` retain the exact workflow review JSON, twelve-helper SHA map and exact source/checkpoint specification. All twelve helper files for each frozen lane were rehashed at staging. Workflow-review `PASS` is not proof acceptance. The projection specification records the next exact proof source a36bf0d6cc5575891dbb517845ae62de3bb29502 and keeps all six roots fresh and strict.

The final accepted archive is a separate deliverable and must retain the complete actual accepted evidence. This compact history omits bulk inherited receipts, inherited binaries, compiled owned binaries and ZIP archives. It neither revalidates the full historical dependency closure nor changes any repository source, action status or claim.

`manifest.json` freezes the path, size and SHA-256 of every staged file other than itself. Its own hash is reported separately for the integration owner.
