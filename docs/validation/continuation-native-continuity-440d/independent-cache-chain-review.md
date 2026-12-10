# Independent dependency provenance review

## Scope and current disposition

This review covers dependency acceleration for the native-continuity action,
not mathematical acceptance or integration of the predecessor. It supplements
`full-independent-source-review.md`.

The immutable predecessor source is
`ce64be11f681e2d7f4a14d503af8c8fc723df174`. The validation-only union commit is
`400b278e117ad0536615737c1e2e3cf2d386ec48`, tree
`a3088ffbf0e78b4c7674a8f3c141d68a4a60271a`; it adds the predecessor's 57 already
published source blobs to primary source commit
`d66911d240fa17ae910f449fdb7a54b0c1396c82`. The validation branch is not a merge
candidate. Publication or integration of the predecessor's separately gated raw
evidence is outside this review and is not authorized by this source-only union.

**Current disposition: the 40 unaffected predecessor modules qualify for reuse;
the 16 imported affected predecessor implementations require fresh receipts.
Whole-action compiler and executed-audit acceptance remains pending.**

## Why source identity alone did not qualify the affected descendants

Five required current-main prerequisites were missing from the available exact
output cache. Rebuilding their unchanged source with the same official Lean
binary produced successful strict compiler results, but some rebuilt compiler
facets differ from the predecessor's recorded import hashes. In particular,
matching source, `.ilean`, and `.ir.sig` do not establish equality of the imported
`.olean`, `.olean.private`, `.olean.server`, or `.ir` bytes.

The review therefore does not transfer the old descendant receipts across this
difference. The chosen repair is to re-elaborate the affected descendants against
the actual regenerated prerequisites. No gate was relaxed and no inference of
binary equivalence is used.

The five changed prerequisite output roots are:

- `JainFirst.Analysis.UniformBanachParameter`
- `JainFirst.Pairwise.NativeOrdinaryTwistedEquationBanach`
- `JainFirst.Pairwise.NativeTrineRestoredEquationModel`
- `JainFirst.Unconditional.DiscEquationContinuity.Generic`
- `JainFirst.Unconditional.DiscNonlinear.CompletedFaceActualGaugePhysicalValue`

All five presently have strict exit-zero receipts and stable measured inputs.
These are prerequisite compiler results, not acceptance of our action.

## Independent checks completed

The reviewer independently traversed the source graph backward from changed
outputs to dependents. It identifies exactly 16 affected predecessor
implementations imported by the target. The predecessor's own `Audit` is the
seventeenth module in the complete affected inventory, but it is absent from the
target's dependency cone and is excluded from reuse.

For all 40 unaffected predecessor modules, the reviewer independently recomputed
the source SHA-256 and Git blob identity, all 984 currently resolved compiler
import facet hashes, and all 240 producer output/namespace facet hashes. All
matched; no affected module appears in this admission set. The 483 omitted
inventory entries are exclusively Lake `.hash`/`.trace` bookkeeping files.
The six checked compiler-related facets are `.olean`, `.olean.private`,
`.olean.server`, `.ilean`, `.ir`, and `.ir.sig`.

The checks used the actual resolved namespace files, not only the recorded
strings. The 40 admitted modules' namespace entries are symlinks to the
hash-verified original predecessor outputs. The original source-cone inventory
also records zero differences and zero missing sources across the 3,143 project
source bodies against the immutable predecessor pin. Source identity is
documented separately from output qualification.

The reviewer also queried the public Git objects independently. The validation
commit has exactly the stated parent and tree; comparison with its parent lists
exactly 57 added files in the predecessor directory and no other changes. Every
added remote Git blob equals its immutable predecessor source-binding blob, and
the eight remote owned Lean source blobs equal the current local implementation
and audit files. There were no mismatches in either set. This verifies the
validation tree's stated source scope without transferring or publishing raw
peer evidence.

The strict driver binds the module source, compiler, unchanged repository gate,
actual immediate-import component hashes, generated outputs, and log. It tests
those measured inputs again after compilation. A whole-chain claim must join
these immediate-import receipts recursively with the 40 admitted predecessor
modules and the base donor qualification; it must not describe cached transitive
modules as freshly compiled.

## Evidence bindings for this checkpoint

| Record | SHA-256 |
| --- | --- |
| `predecessor-unaffected-qualification.json` | `d010ba58b1c15cff04b113051f972c2fa326d747cde52464a365bde10f39961b` |
| `predecessor-facet-delta-scope.json` | `4e6cadbff5738969aea914d9d57aab654fb3c6ea16777a0f96fb043ed4ea8e78` |
| `predecessor-binding.json` | `283052767d2b3245f051f9c91a1a22d261176d2e0ec9a51bc4ec387dec6fa1b2` |
| `full-predecessor-source-binding.json` | `5a874767967af2930269abfedce8f30c7b0492d61e97c65ca5ad9601eca6f851` |
| Strict driver `check.py` | `af13f17aee30611a397f39aad5570511fb3467271b4c8366a039f00c18229ee5` |
| Official Lean executable | `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` |
| Repository `lean_gate.py` | `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e` |

These records currently live in the task's private build directory. This note
publishes conclusions and hash bindings only; it does not republish a peer's raw
archive or substitute for the final own-root source-and-evidence packet.

## Owned evidence preparation helper: source review

The reviewer inspected `export-owned-evidence.py` at SHA-256
`cd6f1000a4071c29e0eb92c5c9e138664be0606c1899d41abaf1b58a7719b5fe`
and `reproduce.md` at SHA-256
`f4baf6479df9c3c4f180d76f1f88985b82edac54c27e2df6023539e511c49418`.
Their proposed preparation scope passes source review. No export was executed
as part of this review.

The helper fixes an eight-root source/output allowlist, demands exactly six
generated facets per owned module, and checks completed stable strict receipts,
source pins, actual source/output/log hashes, and the final wrapper's source
union. It copies only explicitly enumerated files. It does not crawl a cache,
include imported binary bodies, package a peer archive, upload anything, or
change source/status. A new resolved destination is prepared separately and
renamed only after selected inputs have been rechecked.

The review requested that the source-graph parser be bound as part of the
development harness. The wrapper now hashes the actual `import_parser.py`
before and after its run, and the helper includes that exact hash-checked
parser text with the other local harness files. The unchanged repository
common gate remains the compiler gate. The portable reproduction recipe uses
the complete validation Git checkout and ordinary locked Lake dependency
handling; local diagnostic harness paths are documented as forensic evidence.

The helper checks the provenance JSON files' existence, parseability and file
hash stability; it does not by itself prove the semantic dependency join.
Independent review must still reconcile the final dependency-join report with
the actual fresh/cached producer outputs and common-run inherited/import
fingerprints. Likewise, successful preparation does not replace review of the
executed exhaustive audit or authorize upstream integration.

## Remaining acceptance checks

The final review must verify successful fresh receipts for the 16 affected
predecessor implementations, rebind every imported facet to the actual
fresh-or-qualified cached producer, and verify all eight owned implementation
and audit roots against the final source pin. The executed exhaustive audit must
be reviewed for full public types and contract bodies, actual-origin coverage,
and the exact standard axiom allowlist. Any compiler repair that changes owned
source requires updated source hashes and a new validation source pin before
acceptance.

If a source-identical hosted common-gate run replaces the local route, review
its actual checked integration, complete plan, fresh receipts, dependency
provenance and audit transcript separately. Such a run is an alternative
source-bound execution, not a successful completion of the interrupted local
run. It does not need to reproduce the local cache history, but must independently
satisfy the same source, fresh-root, type, axiom and evidence obligations.

## Isolated resume and bounded-reader review

After an interrupted local loop and a setup process terminated with exit 137,
the build agent created a separate `build-resume` namespace. The earlier
namespace and recorded diagnostics remain intact. The first resumed compiler
attempt for `EquationRepresentative` returned gate exit 247 with stable measured
inputs, an empty Lean log, and no outputs. This supplies no successful theorem
or elaborated-type evidence; the process failure must not be described as a
Lean proof error or as a completed prerequisite.

The reviewer inspected the bounded reader `stream_json.py` at SHA-256
`7a81be2e0b059022b08f77998ad11f3800ce816e4757578da43b878c55719b2a`
and initial admission driver `finish_resume.py` at SHA-256
`45fd7879f076a2d928816208538b1dcf3be22263cff862f1b4e5fa4bab55db85`.
The reader admits the actual canonical, nonempty module-object rows one at a
time. It decodes keys and member values with the standard JSON decoder, bounds
line and member sizes, rejects malformed member boundaries and repeated target
objects, and yields a full-file digest only after complete exhaustion. The
admission caller rejects duplicate module keys and writes its ready receipt
only after checking that completed digest and the expected module count.

An independent streaming pass reproduced the baseline file SHA-256
`d158ebcad15b91d8aa862d73c849d6fa711df1ca8808273efd1bb0d728b0688e`.
It counted exactly 11,372 unique module rows, including 3,082 project modules,
with no invalid module names. The inventory's admitted flag, candidate counts
and compiler hash agree. The pass did not load the complete qualification or
source graph into memory. Small semantic probes independently checked nested
objects, escaped keys and Unicode against the standard JSON interpretation;
truncation, missing/trailing member commas, a repeated target section and a
member exceeding its byte budget were all rejected.

For reproducibility, the ordered newline-delimited `[module, source_hash]`
table has SHA-256
`dabbebd38e72d16daa09d01884355b5d8fa175f976984147d5c379870ff27958`.
The corresponding ordered table of `[module, {facet: output_hash}]`, with
sorted object keys, has SHA-256
`2cee1a7290295352ce8b74c6b8e908ce6568e3ab2c1ec90cc4fd892e9bb94234`.
The unchanged common gate was separately rehashed to the recorded
`83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e`.

The review found one precise limitation in the initial resume receipt: its
baseline loop rehashed output facets, while current source hashes were checked
only for the explicitly copied fresh modules. Its `sources_unchanged: true`
field therefore relied on earlier source qualification rather than a new
whole-admission source check. The build agent retained that original record and
issued a separate bounded source-recheck receipt, reviewed below.

### Later explicit source recheck

`verify_resume_sources.py` at SHA-256
`03ca2c1cbf9ee065f2f0fedd8d17e7df5488f06440555f23bb352f2fa010a6ba`
explicitly rehashes each admitted source and compares it with the source hash
from the matching baseline, unchanged-predecessor, or completed diagnostic row.
The later passing `resume-source-recheck.json` has SHA-256
`3338d38ad02edac739e323b09963f41847ab904e29b5a7fd36e3c2d98ee561ab`.
It checks all 11,423 admitted modules: 11,372 baseline, 40 unchanged predecessor,
and 11 completed diagnostic modules. Its sorted compact source inventory
digest, including the recorded source path and qualification kind, is
`8cf8a07a380b4e2f97af576a2f70d4f2e24aadc914eb5373b4073df740d353ab`.

Independent review checked this script and receipt, and independently verified
the receipt's hash bindings to its actual script, reader, original admission,
unchanged-predecessor qualification and all eleven completed diagnostic
receipts. All match. The new qualification script differs from its earlier
version solely in the private build-directory constant; source resolution is
unchanged. The gate is also bound to both its earlier SHA-256 and primary Git
blob `6ca3bf0ddf9629f721a4c1c494534d33da641d4b`.

This later explicit pass resolves the source-check limitation without rewriting
the original admission record. It does not turn the resource-terminated
compiler attempt into a success, complete the remaining fourteen predecessor
implementations, establish the final dependency join, or replace the owned
fresh gate and actual audit review.

### Reviewed local-resume text packet

The reviewer independently enumerated the 17 files in
`local-resume-checkpoint/` (83,964 bytes), checked all 15 copied-file manifest
entries against both the packaged bytes and their originating files, and
confirmed that every file is UTF-8 text. There were no mismatches. The generated
README and manifest are the two additional files. The manifest SHA-256 is
`0868db117666b05a807ea0bb49f4803868add1ab5272abd00b24bf575d6c7fc2`.
All eight owned source SHA-256/Git blob records were independently compared to
the actual local files and both immutable source commits, with no differences.

The packet preserves the original admission record and the later successful
11,423-source recheck as separate documents. Its failed compiler receipt records
exit 247, `status: failed`, stable measured inputs, no output facets and the
empty-log hash. The README correctly treats signal 9 as a consistent
interpretation rather than a demonstrated kernel OOM attribution, and does not
claim the process observer proves time spent waiting. This is an honest
diagnostic checkpoint. No imported binaries, peer archive or upstream source
body is included, and no final proof acceptance is implied.

## Hosted source-identical fallback: source scope only

Validation-only draft PR #196 uses trigger commit
`81813f3ac8e508a9a56ffdab97237cec4ae86643`. Independent public Git queries confirm
that its sole parent is `400b278e117ad0536615737c1e2e3cf2d386ec48` and its tree is
the identical `a3088ffbf0e78b4c7674a8f3c141d68a4a60271a`.

The initial proposed integration is
`f83ecb3e493711f5cbf6183faeff06ae2ea67124`, tree
`d367e28a143068407d66565ee223a812ec52bc5a`, with parents
`85955ce94fe9b1d76f637cc34a1f1a47f97a4cd2` and the trigger commit. The complete
213-file comparison with the trigger changes no existing Lean source and none
of the pinned toolchain, dependency lock, standard Lean CI workflow, `ci.py` or
`lean_gate.py`. Its only two added Lean files are `NativeInteriorCharts`'s
`AuditD032` and `ConsumerD032`, neither present in the frozen dependency cone.
The source identities needed by this action are therefore preserved in this
proposed integration. The actual hosted checkout still must be bound by its
execution evidence.

Hosted run `48425469848` uses the existing standard workflow. Its base-diff
planner is expected to treat the 57 predecessor additions and eight owned
modules as 65 fresh roots, which must be confirmed from the actual plan. The
standard checkpoint contains broader dependency/cache and log evidence; it is
not the fixed eight-root, 48-facet owned export described above. The proposed
hosted run must not be relabeled as local validation commit `400b`, a successful
local resume, or a reviewed owned-only packet. No hosted compiler/audit success
has been reviewed in this checkpoint, and the validation PR must not be merged
as a substitute for the upstream owner's integration.
