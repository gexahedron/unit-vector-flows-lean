# Independent audit-method and evidence review

## Scope and current verdict

Reviewer: `mathematical_frontier`, independent of the authors of `Audit.lean`
and the private build controller. This reviewer authored `Core.lean`; this
is an independent review of the audit and evidence method, not an independent
mathematical review of that implementation.

**Audit method accepted; final executable evidence acceptance pending.**
No completed five-root audit gate has been accepted. The last run was
interrupted by an executor replacement. The four mathematical sources had
passed strict compilation repeatedly before that replacement, but those
passes do not substitute for the required completed audit.

This review was reconstructed from the contemporaneous review and observed
receipts after the executor replacement removed `/tmp/jain-573d`, the original
scratch directory and the mounted cache contents. Historical results below
must not be presented as currently rehashed artifacts unless their preserved
archives are recovered and independently verified.

## Exact implementation and audit identities

The four mathematical sources stayed fixed throughout the reporting repairs:

| Source | SHA-256 |
| --- | --- |
| `Core.lean` | `4c8a25f222e16753bc6fc156acbeb84da283c407113836d71fdaa086f8e1f5af` |
| `Family.lean` | `e23f1453c5263070a182308f2ad9440696bfceaa87677f331acce3a46c509630` |
| `Classes.lean` | `30b8aba1b29b8cd0719d9e2be4e04fdaf16b88eb1d748b537e2c420f9dbb7eac` |
| `Paper.lean` | `115c3e93523e922dbfdf237d14f5349c2dfc10d2b2ff23006b8954a84fcc644b` |

They were byte-compared against immutable source commit
`7ef0a2715053df83e5874b056ecbcc681facdc33`. This commit contains the corrected
field-kind audit, not the later output transport repairs.

Reviewed audit versions:

| Version | SHA-256 |
| --- | --- |
| Correct six data / nine proof field kinds | `e09bd52e7318bae7d1360d1b9068599edfdc344136c3327f3f5835c5206ee1db` |
| Thread-local stdout emitter | `89cbde4617b1e1d6970d9ee1a6278820b01fc831e73f5ff8771ac685472ca408` |
| Explicit operating-system stdout handle | `732abeac4885ad4ec64d962d9ba4cc1da78545e553993d509174fe10aaf98e88` |

## Actual-origin coverage

The audit imports all four implementation modules both publicly and with
`import all`. It enumerates the environment by each declaration's actual
module index, rather than filtering a namespace string. This includes
private and compiler-generated declarations. It rejects missing or duplicate
origins, duplicate declarations, absent imports, and an implementation import
under this lane's prefix omitted from the four-origin inventory.

The fixed inventory requires 35 public heads with their exact originating
modules and declaration kinds. It separately requires the supplied-data
constructor and all 15 structure projections. The six data projections must
be definitions: `threshold`, `inverseBound`, `phase`, `inverse`, `correction`,
`normBound`. The nine proof projections must be theorems: `start_le`,
`inverseBound_pos`, `derivative_comp_inverse`, `norm_inverse_le`, `inverse_range`,
`correction_range`, `correction_zero`, `normBound_tendsto`, `correction_norm_le`.
Eleven contract definitions must be public and have complete bodies printed.

The transcript prints complete pretty-printed and raw expression types for
every exported declaration, complete bodies for every originating definition
including private definitions, and the complete proof bodies of all nine
proof projections. It rejects open expressions and the pretty-printer's
truncation marker. It prints an axiom row for every originating declaration,
including private and generated declarations. Private theorem types and
ordinary theorem proof bodies are not printed; no claim that the audit prints
every proof body is justified by this implementation.

## Recursive axiom check

The audit calls the official `Lean.collectAxioms` for every actual-origin
declaration and rejects any axiom outside `propext`, `Classical.choice` and
`Quot.sound`. The installed Lean 4.36 implementation in
`Lean/Util/CollectAxioms.lean` was inspected before the host replacement:
`collectAxioms` creates a nonexporting environment, uses recorded imported
axiom metadata where available, and otherwise traverses kernel declarations.
Calling it on private declarations therefore does not restrict the scan to
the exporting view.

The allow-list alone does not establish that the public theorem has the
paper's intended hypotheses. Separate complete-type and original-contract
review is required.

## Preserved history of unaccepted attempts

1. `1796861093175180128`: all four mathematical roots passed. The audit
   rejected an incorrect expectation that proof-valued structure projections
   were definitions; the reported declaration was `SuppliedCorrections.start_le`.
   The repair enumerated the exact six data and nine proof fields, retained
   all 15 full field types and the constructor type, every implementation
   origin, all 35 public heads and all 11 contract bodies, and additionally
   required all nine proof-projection bodies. The mathematical sources and
   axiom allow-list did not change.
2. `1796861610820371990`: all four mathematical roots passed. The wrapper was
   killed with exit status 137 while the audit ran. Its audit log was empty
   and there was no successful audit receipt. No completed gate was accepted.
3. `1796862765829919690`: the memory-safe seeded namespace passed all four
   mathematical roots. The audit gate reported exit status 247 (a child
   SIGKILL propagated through the Python gate) after 497.85 seconds. Its log
   was empty and it emitted no output facets. Source/import/inherited bytes
   passed the postchecks. The common run returned 1. Its then-preserved
   failure archive had 9,934,721 bytes and SHA-256
   `5c89ab88e6785cc5b67f750e54f038da9800e411fdfb7d0e31b37ee2456aec94`.
4. `1796863848367592140`: the thread-local stdout emitter again passed all
   four mathematical roots, then the audit gate reported 247 at 524.50
   seconds. Its log was empty and it emitted no output facets. Source/import/
   inherited postchecks were stable. The common run returned 1. No completed
   gate was accepted.
5. `1796864579752310254`: the explicit OS-handle audit source was frozen at
   the reviewed `732abeac...` digest. The full five-root run started under the
   unchanged seeded controller, then the executor was replaced. At this
   reviewer's last readable observation no `strict-results.json` existed.
   No successful Audit receipt or transcript was observed. This interrupted
   run is not accepted as a completed gate.

## Common build method

Observed receipts identified the official Lean 4.36 compiler by SHA-256
`db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.
They record exact source and imported output digests, all six output facets,
the compiler command, exit status, complete log digest, and whether source/
import bytes stayed fixed. All roots were checked with warnings as errors,
`-j1` and `-M4096`.

These common controller files were byte-compared with initial main commit
`3743428f6731f92240cbec759b8eb67904d9543e` and were identical:

| File | SHA-256 |
| --- | --- |
| `tools/lean/ci.py` | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| `tools/lean/local_ci.py` | `860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28` |
| `tools/lean/lean_gate.py` | `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e` |

The unchanged common checker excludes every owned basename and companion
facet, topologically orders the owned roots, blocks dependents after an import
failure, hashes actual imported artifacts before and after each compile,
checks sources against the plan, records fresh owned outputs, and rechecks
inherited bytes before retiring borrowed links. Preparation qualifies the
complete imported graph against exact source/output inventories or successful
current diagnostic receipts, reusing unchanged package caches and the
verified runtime. This does not claim a native Lake dependency rebuild.

## Reviewed memory-safe namespace adapter

The first two attempts used the common outer checker, which copied roughly
2.8 GiB of inherited project artifacts into the memory-backed temporary
filesystem. The reviewed adapter replaces that copy with private read-only
symlinks while keeping the planner, gate and `ci.py` unchanged:

| File | SHA-256 |
| --- | --- |
| `fresh_check_seeded.py` | `c74868facd337f82eafc1a3f073eb3b771ab5eb4f36400fcbbeab4458bcedd71` |
| `invoke_seeded_common.py` | `73ec0ddf5b316186b84ddcf620f6652928e3fcb29caffb61db153bd7b8ece06c` |

It enumerates the complete source dependency graph, verifies all admitted
source/output digests, records original logical-to-physical namespace
resolutions and verified runtime files, and excludes all five owned basenames
and every companion facet. It asserts no owned artifacts are seeded before
invoking the unchanged `ci.py._strict_check_seeded` with the full five-root
plan. The invoker checks the driver's digest and uses its signal handlers.

After checking, it verifies the complete source, runtime, artifact and
namespace-binding inventory again, then verifies each private borrowed
symlink's target and digest. Only those inventoried private links are removed;
their targets and fresh owned outputs are preserved. The adapter was
independently accepted before execution as an equivalent fresh-root checking
method with reduced memory use. No diagnostic owned outputs were admitted.

## Reviewed output transport repairs

The first emitter repair replaced exactly six `logInfo` calls with an
`IO.getStdout` writer and flush, preserving every JSON payload, full pretty/raw
renderer, inventory and rejection check. Its semantic delta was accepted.
Further inspection of the official runtime showed that this does not achieve
actual streaming: `Lean/Elab/BuiltinEvalCommand.lean` runs `run_cmd` under
`IO.FS.withIsolatedStreams`, then logs the captured output. The outer
`Lean/Language/Lean.lean` processor also wraps every top-level command in
isolated streams. The initial expectation that thread-local stdout plus flush
removed buffering was withdrawn. A proposed custom command would not have
fixed it either, and no source was changed based on that suggestion.

The final reviewed transport opens `/dev/stdout` once with `IO.FS.Handle.mk`
in append mode and flushes each unchanged complete row directly to that OS
handle. This bypasses replacement of Lean's current thread's stdout stream.
Append mode does not truncate earlier compiler bytes. `/dev/stdout` was
present in the validated Linux runtime. Only the emitter and its descriptive
comment change; all mathematical sources and all audit checks remain exact.
The patch digest was
`8f88b57c9fcef3054f8fdeaff6a2ebd1a92b1df515392ab627ef397ddefa2cb8`, and the final
source digest was independently recomputed as
`732abeac4885ad4ec64d962d9ba4cc1da78545e553993d509174fe10aaf98e88` before and
after application. No source was edited during a live compiler attempt.

## Required final acceptance

A complete fresh run must check exactly Core, Family, Classes, Paper and Audit
with the reviewed final source bytes, then pass an independent transcript/
receipt review. That review must rehash actual snapshots, current sources,
compiler logs, all 30 fresh output facets and actual imported bytes; verify
owned artifacts were not inherited; parse the actual four-origin transcript;
require every public head, field, contract body and origin total; and enforce
only the three allowed axioms.

All five source snapshots must be independently bound to an immutable commit
containing the final OS-handle audit. The original plan's recorded commit must
be preserved separately rather than silently rewritten. The completed archive
must have its exact member inventory and every payload digest verified against
the reviewed run. These executable acceptance steps remain outstanding after
the executor replacement; no total declaration count or successful audit
claim has been invented.
