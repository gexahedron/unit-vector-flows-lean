# Independent review of the 106-module portable diagnostic archive

## Result and scope

**PASS for archive integrity and the stated diagnostic-progress scope.** This
review does not assert a completed Lean contribution gate or mathematical
acceptance of the actual-index attachment. It independently streamed the frozen
archive, hashed every member, and checked the successful receipts against their
source snapshots, current source files, recorded compiler, logs, outputs and
qualified input digests. No Lean compiler was started and no binary payload was
extracted or replaced.

The reviewed archive is
`/home/agent/jain-1d3d/build/portable-progress/fresh-progress-106.tar.gz`.
Its SHA-256 is
`33460c985391bbb38618510bc58891c8f2fe87c8259ea6fa5c9de89809547b95`.
The exact manifest is preserved in `checkpoint-5/fresh-progress-106.manifest.json`;
the detailed check results and source bindings are in
`review-portable-progress-106-paper-review-hashes.json`.

| Item | Independently checked value |
| --- | --- |
| Compressed archive | 38,597,524 bytes |
| Regular archive members | 1,026 |
| Passed diagnostic receipts | 106 |
| Fresh compiler artifacts | 636, exactly six per passed module |
| Fresh artifact bytes | 99,641,385 |
| Owned implementation diagnostic passes | 8 |
| Current nonpass receipts | 7: six blocked, one failed |
| Historical diagnostic members | 41 |
| Recorded direct-import artifact bindings | 2,604 |
| Integrity or binding errors | 0 |

## What was verified

The outer digest agrees with both the checksum sidecar and the summary. The
embedded manifest agrees byte for byte with the external manifest. Every archive
member has the declared size and digest. All members are unique regular files
with safe relative names; there are no links, absolute paths or parent-directory
components.

Every passed receipt records exit code zero, stable inputs, the pinned compiler
digest, the exact Lean executable, `-DwarningAsError=true`, and `-j1`. Each literal
source command argument is the corresponding original repository source. All
106 archived source digests agree with both their receipts and the current
repository files at review time. The three pinned configuration files also match
the current repository. Historical source commit identifiers are preserved
separately from the current source hashes; they are not presented as the commit
of every newly packaged byte.

Every passed receipt has exactly the expected `.olean`, `.olean.private`,
`.olean.server`, `.ilean`, `.ir` and `.ir.sig` outputs. Their actual archived bytes
match the receipt and module-manifest digests. All 636 output files are accounted
for by those 106 receipts; there are no additional output artifacts. Every passed
log matches its recorded digest. All 2,604 recorded import artifact digests agree
with the frozen qualification metadata, another archived successful output, or
the bound official-runtime recheck. This is a binding check against the preserved
qualification evidence; it does not claim a new independent compilation of those
dependencies.

The runtime metadata digest agrees with the qualification record. The current
Lean executable hashes to the pinned compiler value
`db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.
The fuller independent runtime-distribution and dependency qualification review
remains recorded in `review-checkpoint-3-paper-review.md`. This archive review
does not repeat that entire runtime read.

## Exact owned progress and preserved failures

The eight owned modules with successful strict diagnostic receipts are:

- `FiniteHEndFrames`
- `FiniteHNativePhase`
- `FiniteHPairedRoundEnds`
- `FiniteHPhysicalFrame`
- `FiniteHPrism`
- `FiniteHPrismClass`
- `FiniteHPrismClosedDifference`
- `FiniteHRoundReadback`

All names above are under
`JainFirst.Unconditional.ContinuationActualIndexAttachment`.

Neither `FiniteHAnalyticLoop`, `RetainedKAnalyticLoop`, nor `Audit` appears in the
passed module set. The finite-H loop's exit `-9` is preserved as a nonpass
receipt, with its exact failed source, receipt and log in the historical
resource-signal record. The six blocked receipts are also separate from passed
receipts. Two historical finite-H loop source snapshots are retained as source
history; neither is bundled as an accepted compiler output. An external signal
and an empty compiler log establish no Lean source diagnosis by themselves.

## Portability and reproduction boundary

Only the fresh, receipt-backed `JainFirst` compiler artifacts are bundled as
binaries. The remaining files are configuration, source, logs, JSON metadata,
JSONL observations, or Python tooling. The archive includes no native donor,
third-party package, Lean runtime, or compiler binary. Qualification metadata
contains paths and digests identifying such dependencies; it does not include
their binary bodies.

The package therefore supports checked reuse in a separately prepared, matching
dependency environment. It is not a self-contained Lean installation. Before
reuse, verify the outer and member digests, exact compiler and configuration,
current module source hashes, and every relocated direct-import artifact digest
from the original receipt. Refuse to overwrite a different existing artifact.
The archived scripts and receipts preserve their original absolute host paths,
so relocation must be explicit and retain these checks. The diagnostic builder,
dependency survey, snapshotter, packaging script and unchanged-common-gate
launcher are all present and hash bound.

The manifest explicitly states that reused diagnostic outputs do not count as a
fresh owned-root gate. The full common fresh contribution gate and final
type/origin/axiom audit remain pending. The portable archive preserves completed
work and the honest failure history without promoting the action.

## Hash binding

| File | SHA-256 |
| --- | --- |
| `fresh-progress-106.manifest.json` | `a00646632a10f2f3bdc1b5cff2de98f8a9fc8993cac0517b5bb6d163b6c930a0` |
| `fresh-progress-106.summary.json` | `465fcf27b7534ab1f2a774a413a4a04d589f934bdfe933b9331f00ee3580772b` |
| `fresh-progress-106.sha256` | `a10d5e8248cc01781ec72ee9b7f63ec90357332d26f7729b56fb46945ef7678f` |

Reviewer: `paper_gap_review`, independent of the archive author. The streaming
verifier is
`/home/agent/jain-1d3d/build/diagnostics/review_portable_progress_106.py`;
its digest and every current compiled-source binding are preserved in the
companion review JSON.
