# Complete ordinary-cohort dependency qualification

The bounded imported-byte verifier completed successfully for all 3,345 modules
in the recovered ordinary checkpoint cohort. It checked the current sources,
original successful compiler receipts and logs, all 20,070 physical compiled
companions, and 135,103 recorded input bindings against 31,144 actual input
files. No binding failed and no checked file changed during the verification.

This is dependency acceleration evidence. It does not mark the interior-chart
action accepted, install this cohort into another build, or replace fresh
warning-as-error checks of the owned implementation roots and exhaustive
actual-origin axiom audit.

## Evidence

| Item | Result |
| --- | --- |
| Original checkpoint producer | Run `47831765399`, proof commit `653507215f907fd3bca795e79e83d4c6719d45c5` |
| Bounded transport producers | Runs `48351871373` and `48360512330` |
| Current source and original receipt records | 3,345 |
| Exact six-companion output files | 20,070 |
| Original input bindings | 135,103 |
| Unique actual input files | 31,144 |
| Failed bindings / changed files | 0 / 0 |
| Historical `warningAsError=false` / `true` | 3,341 / 4 |
| Measured peak resident memory | 23,220 KiB |
| Measured elapsed time | 20.43 seconds |

The original flags remain unchanged. The earlier 2,732-module cohort contained
only `warningAsError=false` receipts; its extension adds four historical
`warningAsError=true` receipts as well as further false receipts. The four true
records are `JainFirst.Analysis.NativeCurveLocalFullness`,
`JainFirst.Native.StripChartIndexTwoRealCoordinate`,
`JainFirst.Native.StripChartKernelBoundRealCoordinate`, and
`JainFirst.Pairwise.NativeBaseStageLocalFullnessKernel`.

The full qualification is preserved as
[`cache-qualification-combined-d032.json.xz`](cache-qualification-combined-d032.json.xz),
with a readable scalar summary in
[`cache-qualification-combined-summary.json`](cache-qualification-combined-summary.json).
The exact executed verifier is preserved, byte for byte, at
[`tools/lean/native_interior_imported_bytes_check_d032.py`](../../../tools/lean/native_interior_imported_bytes_check_d032.py).
The progress and resource logs are retained beside this review. These are
path-specific replay records for this isolated task environment; the recipe
checks its pinned paths and fails if an input is absent or differs.

## Authentication and bounded execution

The verifier pins the transported index, original inventory, receiver report,
Linux compiler, and independently recovered external-input qualification. It
loads one bounded original module receipt at a time, hashes file contents in
1 MiB chunks, and stores the large lookup tables in SQLite with a 2 MiB page
cache and file-backed temporary storage. It never loads the complete cohort
index or complete imported-file map into a Python dictionary.

For every module, it checks that the original receipt was successful and stable,
its before and after input maps agree with the transported record, its source
and compiler match the current inputs, its original log is unchanged, and all
six original output hashes match the actual recovered files. Each recorded
project, package, toolchain, source, and configuration input is then resolved
to an actual file and hashed. Missing recorded `.ilean` files receive no
exception. File identity, size, and timestamps are checked again at the end;
the immutable index is also hashed again.

| Pinned item | SHA-256 |
| --- | --- |
| Complete cohort index | `f918a7a803b8284bc7593096302bdf8933f0f5fb66805caae917e5a1eb7214a9` |
| Original checkpoint inventory | `2a920c9c2892e0eaa0895ebc8a3f9edb141049f067e4d0d8b3de18a2b769f51f` |
| Extra transport report | `47ad551d4a3c82649f7f74e973c48e9baa1b45e979bc08451963b69b1a775caa` |
| External-input qualification | `7ba1ff82a722ba8536d17081cc99a644a9072f30bdc671621e52463408ec31a9` |
| Executed and preserved verifier | `8e74e0d8a069795d46eb257bc1ac31cf4fc8bcdcdd7c76920249c2301fb255c6` |
| Full uncompressed qualification | `ffb9d2cffa57beab09e2f14b5c4756ceccba66ad0bdbd8cd1578784ddfa3c2fa` |
| Preserved compressed qualification | `faf49bfc4a81dd1166400fd44bca13c4eb95e514001510ebbdfcc79f90b6c116` |

The uncompressed record is 8,464,523 bytes; the compressed copy is 1,801,476
bytes. The compressed copy was decompressed in a stream and its full SHA-256
was compared with the completed original record.

## Limits on reuse

The cohort is internally qualified against its actual recorded imports. A
future build that combines these old outputs with newer cached descendants or
fresh local successes must check those candidates against the bytes selected
for that new build. The previously calculated 99-module fresh frontier is a
planning projection, not evidence that such a combined build was installed or
compiled. No Lean process was launched during this qualification.
