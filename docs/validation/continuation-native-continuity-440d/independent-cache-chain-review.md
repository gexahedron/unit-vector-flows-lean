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
