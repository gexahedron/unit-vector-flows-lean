# Independent review of the reconstructed metadata transaction

Reviewer: `/root/frontier_review`. This is a read-only review of the newly
reconstructed implementation, not a claim that the lost applier was recovered
byte for byte.

## Reviewed files and result

- `blueprint-staging/apply_metadata.py`: SHA-256
  `5d0c977d41752b6ce956fe8e0d6af66ebc55edea7b65a17b429eb8333ea989e4`.
- `blueprint-staging/stage_frozen_edge.py`: SHA-256
  `ce3bdb385d0202a6519c6325d8eaa36be696d2a160edd65e702dea9089947f17`.

No concrete remaining scope, source-boundary, or concurrency-guard defect was
found at these hashes. Python syntax parses and all nine support-file pins
match. The geometry preparation function was executed on current repository
inputs in memory only. It returned 608 nodes and 1,408 edges, with every node
subtree and every unrelated edge subtree unchanged. No canonical files were
written, no synthetic passing receipt was constructed, and neither acceptance
nor `--apply` was invoked.

## Scope and geometry

Only the two claimed local-fullness actions may change status and evidence.
Their statements, assumptions, titles and witness conventions remain protected
by exact original-action hashes and permitted-field comparisons. The ordinary
action retains all six direct dependencies. The trine action replaces exactly
one incoming dependency, from the witness-erasing recovered-index action to
the coherent class-addition action. The recovered-index action and the collar
consumer are preserved.

The geometry helper derives the replacement edge from the existing endpoint
ellipses. It requires the complete layout to return to its original value after
reversing that one edge replacement; this protects node positions, unrelated
edge paths and all other layout subtrees. Frozen inventory changes are likewise
reversed and compared. The lock changes only the authorized file digests and
reason; node and edge counts stay fixed. Its input hashes are now checked
against the applier's own original snapshots, so separately prepared geometry
cannot silently be based on different files. The helper is executed from the
exact checked bytes, with optimized Python refused because the geometry and
repository builder use assertions.

Unrelated current action records, source reviews, catalogue evidence, manifest
fields, reference contexts and citation IDs, and other coordination paragraphs
are explicitly preserved. Conditional prerequisites are recalculated from
current statuses, while all reviewed theorem hypotheses remain recorded. A
regression of another direct proved input or an empty conditional list causes
a refusal rather than an automatic status expansion.

## Acceptance and source binding

The transaction requires a real expanded PASS receipt and its explicit digest,
the exact proof and run, exact independent verifier/helper bytes, and an
explicitly hashed code-review input. It checks all ten fresh strict source
records and flags, the 9-owner/28-head inventory, declaration kinds, and the
permitted recursive axioms. The owned source review must match the accepted
source hashes.

All accepted project sources and root configurations must match both the
immutable proof tree and the integration HEAD. The complete tracked worktree
is then bound to HEAD by actual Git blob hashes and file modes; the Git index
must also match. These checks cover builder inputs beyond the direct proof
closure. The actual unmodified repository builder is mandatory, without any
relayout flag. After building, the applier rechecks HEAD, index, non-owned
tracked inputs, every accepted source/configuration, preserved read inputs,
and the external support files. Unexpected tracked changes reject integration.

The exact reconstructed verifier, provider helper and independent review are
copied as owned evidence, with their hashes in the integration record. These
copies let a future reviewer inspect the implementation actually used after a
temporary executor loss.

## Concurrency and failure handling

Two concrete findings from the initial reconstruction are now fixed:

1. A dangling symlink no longer counts as an absent destination. Reads use
   `O_NOFOLLOW`, regular-file checks, `lstat` identity reconciliation and explicit
   absence checks. Every input and destination is compared again before writes.
2. Generated outputs are no longer attributed to this process merely because
   their bytes changed during the builder. Automatic rollback covers only the
   exact metadata/evidence bytes this applier knows it wrote, and only while
   the current bytes still match. Conflicting writes are left untouched.
   Generated outputs on failure are left for manual resolution, with exact old
   backups and current fingerprints recorded. No failed transaction is marked
   publishable.

The script performs no Git staging, commit, push or merge. It is a guarded
multi-file update, not an exclusive filesystem lock or an atomic transaction
across the whole repository. An abrupt process or host failure can still
require recovery from the prepared transaction and backups. Root must inspect
the generated diff/rendered data and reconcile fresh remote main before
publishing. These practical limits are explicit rather than hidden behind the
compare-and-swap checks.

The independent-code-review input for final integration must include the
completed complementary provider-helper review as well as the core review;
this document does not substitute for either acceptance implementation review
or a successful hosted result.
