# Backup location and reproduction notes

Status at preparation: **PREPARED_NOT_EXECUTED**. This refers to the proposed warming/publication flow. The bounded tests and source reviews recorded in the preserved files have already occurred; this backup adds no execution, mathematical acceptance, or source/status change.

The adjacent `publication-warm/` and this `text-transport/` directory preserve exact reviewed source bytes. No executable workflow is installed by this backup. All 27 warming execution pins remain unresolved. Root and build_environment must review the actual authenticated pin substitution and final rendered control before any warming execution. The fixed main observation is historical, not a freshness claim.

## Preserved review references

The warming receipt's original absolute review path now corresponds to `../publication-warm/independent-review.md`, with the same SHA256 `20c89e0223c0c8ba12b53d0dd74b55371e15af1bae4947afe5b78ec2909110df`. Historical receipt paths and recorded hashes were not rewritten.

Selection_review independently read the two JavaScript implementations at hashes `94b58d852e1d486cbc41439b4265d4dcea8e0a590cbaaaec4b3318a583849222` and `0af6b36828010295238758067cd3143ef5a05799a4f47707c239770b0029329c` and reported a bounded source-review PASS. That review covered strict scalar UTF-8, SHA256 arithmetic, the frozen Python tokenizer, edit bounds, schema/path binding, and result hashes. It did not perform a new test run or grant publication/Lean acceptance.

## Python producer usage

From a disposable copy of this directory, using exact UTF-8 before/after files:

```sh
python3 -B text_delta.py /path/to/immutable-before.html /path/to/reviewed-after.html \
  --repository-path blueprint/index.html > /path/to/new-delta.json
```

The producer reads bytes and decodes strictly without newline normalization. The receiver usage and explicit hash-function argument are documented in `README-js-receiver.md`. A verified reconstruction must still pass the separately authorized publication review.

## Reproducing the recorded tests

No tests were rerun while preparing this backup. The original test receipts remain exact. To rerun, use disposable copies so a harness cannot overwrite these historical receipts.

The warming harness requires Python, PyYAML, and Bash and resolves its preserved snapshots relative to its own file. In a disposable copy of `publication-warm/`, its documented unittest command exercises the bounded fixtures. It performs no live producer execution.

The JavaScript harness requires Python and a `node` executable on PATH. Its implementations themselves require no Node or browser APIs. The frozen harness intentionally uses the original absolute baseline fixture path:

`/tmp/trine_blueprint_e097fe1_6e3577/snapshot-provenance/published/blueprint/index.html`

Retrieve the exact `blueprint/index.html` bytes from immutable repository commit `e097fe1a06337aacb53f999801ffe114b7fec07a`, Git blob `4b3ae8d3a756aa2fe6c13e1d6ba658dd60efbe18`, and verify SHA256 `1cbec441efbf45dddc99cfe00d8fe5a7e3e0acac7951dcdf1f76acb1a43dd49e` and length 4,340,854 before creating that fixture in a disposable environment. If the path already exists, verify it rather than replace it. Then run `python3 -B test_text_delta_js.py` from the disposable text-transport copy. The harness writes only its small receipt and delta packet beside itself, and keeps the changed index in memory.

The 361-byte `index-one-field-fixture.delta.json` is retained because the exact historical receipt and README reference it. It is explicitly a test-only metadata change, not a publication payload. The 4.34 MB baseline, changed full index, dependency archives, temporary payloads, bytecode caches, and pending baseline work are excluded from this backup.
