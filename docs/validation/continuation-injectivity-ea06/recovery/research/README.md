# Recovery research and transport drafts

The mathematical source and original hosted producer are unchanged: proof `464dd537240853d278e3bb76c383ebbff0ecc14e`, controller `e2cac9ff7b950d90cb66649a3cffb891e61145d0`, run `48447907524`, attempt 1. The action remains Open.

## Packet verifier

`verify_hosted_packet_draft_v1.py` preserves the first transcript reconstruction after the second execution-host loss. It was not claimed byte-identical to the lost local revision, checked, executed, or cleared. Its header lists the original outstanding review issues.

`verify_hosted_packet_draft_v3.py` is the subsequently revised source (Git blob `0a65ce00ec52e712d2bc4d7a9cff3936a37e4ce0`, SHA256 `265cbd11957487c3505de97cccd26b6ee4c5785ee9bb4d693a9acaa88ffe0395`). Independent source review and Python syntax compilation passed on its exact bytes on the third host. Its creation-time draft header is preserved unchanged. The later review result is in `independent-recovered-review.json`. No real hosted packet has yet been reconciled by it, and no mathematical acceptance is granted.

## Optional raw artifact transport

`raw_exporter_draft.py` and `raw_exporter_workflow_draft.yml` preserve a separately reviewed fallback for exposing raw artifact bytes through GitHub if a local reader is unavailable. They are research files here; the workflow is outside the executing workflow directory.

The exporter requires an exact completed run and artifact ID, size and digest; those artifact constants are deliberately incomplete and fail closed. It authenticates the outer ZIP and complete inner packet before creating detached Git blobs. It creates no trees, commits, refs, Lean output, or proof-status changes. The complete archive is partitioned losslessly into bounded base64 text, and every raw JSON/log member has bounded UTF-8 parts with byte offsets, lengths and hashes. Root retains the only attachment/publication step.

The exact helper is Git blob `282afc4c97805e32fd52c097b65bf428fe4139de`, SHA256 `172bc013b09582566f71012e8cae007b7d48311a0cb004455c479695a1b015d3`. The workflow is blob `73c2b041694db22819fb108784d72aea604da009`, SHA256 `964ce740d900f327cb0a52b5e7359d44d7b55c6bcedd717b913637ecee197a7d`.

Python syntax and seventeen pure synthetic transport checks passed; `exporter-pure-checks.json` records their scope. No external API or Lean process was invoked by those checks. The original reproducer is preserved byte-for-byte as `test_exporter_original_reproducer.py`; it expects the helper under its original name `continuation_injectivity_ea06_export.py` in `/home/agent/jain-ea06/gap-scout-drafts`.

Actual artifact pins, real transport execution, fresh compiler and exhaustive Audit evidence, independent original-contract/evidence review and final current-main integration review remain pending. None of these research files changes that acceptance boundary.
