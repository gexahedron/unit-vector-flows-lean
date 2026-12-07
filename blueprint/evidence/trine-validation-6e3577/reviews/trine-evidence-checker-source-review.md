# Independent source review of the frozen trine evidence checker

Date: 2026-12-07  
Reviewer: gap_selection  
Author: build_environment  
Result: PASS for this offline review tool at the hashes below.

This is a review of evidence-checking code. It does not report a passed Lean run,
an accepted Actions artifact, or a formalized blueprint action.

## Reviewed files

Files are under `/workspace/scratch/6e35771f3037/reviews/evidence_review/`.

| File | SHA256 |
|---|---|
| review_trine_evidence.py | bb2579da7b18a9607591b157ee6dbe03d0dc497a012c8899df792f3ca2b38a44 |
| test_evidence_review.py | d6a718fdbfc3a08f0414299118b72a40c054fa355727ba924b67eaf25b632caf |
| README.md | f287783276c2dda125b860aacc2efe6aed10da04c30c714519b0f539caba9b0f |

I independently ran `python3 -m unittest -v test_evidence_review.py`.
All 19 tests passed. These tests use explicitly synthetic transcripts, paths and
archives. They test rejection behavior and provide no Lean execution evidence.

## External trust boundary

The checker accepts an independently constructed context file. It does not query
GitHub to authenticate that file. Before invoking it, a reviewer must obtain the
completed run, exact matrix job and its successful conclusion, exact artifact and
its SHA256, run attempt, event commit, actual executed workflow commit and blob,
and workflow reference through authenticated GitHub records and logs.

In particular, success of the other matrix job is insufficient. The archive must
be the exact proof job's artifact for the independently established run and
attempt. The executed workflow must be fetched at the actual control commit and
its Git blob and SHA256 checked independently. The artifact's own identity files
must not be copied into a file and then treated as external authentication.

Within that boundary, the checker binds producer fields, source pin, run/attempt,
event/workflow identity and the exact reviewed workflow bytes to the external
context. It distinguishes proof source, event commit and executed control commit.

The two supported proof pins are:

- equation-passage: `e0c3591d69ed3b004d06b60526d035153b4f7655`;
- compactness-selection: `49007d9d917813ecb02bab076f95806765472c1f`.

This review does not authorize applying these two profiles to the separate
NativeTrineIndexTwoBreaking package.

## Archive, sources and compiler receipts

The checker hashes the ZIP against the external digest before reading it. It
rejects unsafe member names, duplicate file members, symlinks, an excessive
uncompressed size, and an incomplete or excessive inventory. Every inventoried
file's size and hash is checked. It reads archive members without extraction.

The exact action, manifest path/hash, source commit, roots, audit list, source
hashes and matching incremental/fresh plans are checked against fixed reviewed
profiles. The source bytes for every owned root are exported and rehashed.
I independently compared both profiles' root hashes with the frozen local proof
sources and found no mismatch.

The optional upstream source map is supplementary and cannot override fixed
reviewed hashes. The documented map was independently checked to contain 2,313
entries with SHA256
`a008fbdb350df84efd7a9af3ae4568f22355b42356e1e4a76c8841ad5adb8343`.
Source and compiled inventory shards must be contiguous, have the right source
identity and inventory label, have no repeated paths, and contain valid hashes.

The current incremental pass, fresh pass, stable-input marker, reviewed compiler
ABI/configuration and memory limit are required. Each root's compiler hash and
source hash must agree with the reviewed identity; actual and compiler command
vectors must agree and have the expected warning-as-error, single-worker,
8192 MiB and source/output arguments. Root output paths must share the same
workspace, and the independent expanded Check is required last.

All six exact compiler output parts are required per root: .olean,
.olean.private, .olean.server, .ilean, .ir and .ir.sig. Their bytes are hashed and
matched against each producer receipt. Extra output artifacts are rejected, and
compiler logs are hash-bound to their receipts.

## Import freshness and inherited dependencies

Every directly reported owned part, including all six suffixes, must resolve to
the corresponding already compiled private output. A cached owned artifact is
rejected even when byte-identical to the fresh artifact. The producer must precede
its consumer in the receipt order.

Common strict receipts retain the raw paths reported by Lean, while the frozen
wrapper records absolute resolved paths in its companion census. The reviewed
normalization accounts for this difference: it normalizes raw paths relative to
the derived absolute checkout prefix without changing the archived receipts.
Aliases must have equal hashes, and the normalized .olean keys must exactly
match the wrapper's companion census. A relative path to a cached owned part
still fails the fresh-output requirement.

Inherited private namespace imports are mapped back to the corresponding stable
original build-census paths. All six companion keys are required for every
reported .olean. Each companion's presence or absence, path and hash must agree
with the matching fresh output or inherited compiled-input census.

The full reviewed checkpoint pin is required in producer metadata. If a fetched
checkpoint receipt is present, its complete pin and compiler identity must also
match, including run, attempt, artifact ID, producer head SHA, source commit and
archive hash. The receipt is explicitly classified as dependency progress.

## Exhaustive audit and original-contract evidence

I compared both parser schemas with the actual fixed Lean Audit sources.
Equation passage expects the two-owner, four-theorem actual-origin census.
Compactness selection expects three owners and 17 manual public heads:
12 theorems, four definitions and one inductive structure head.

The checker verifies every actual-origin axiom row, unique declaration names,
required public head names and origins/kinds, per-owner counts, total counts,
privacy, and the exact permitted recursive axiom subset
`{propext, Classical.choice, Quot.sound}`. Selection additionally requires
export counts, kind counts and the complete elaborated public-type inventory,
whose fingerprints must agree with the actual-origin declaration rows.

The fixed expanded Check source is hash-bound and freshly elaborated after the
implementation/audit roots. Its expected axiom message is checked by its own
Lean `#guard_msgs`; an empty captured Check log therefore is not itself a
failure. Equation Audit does not emit elaborated types, so its original-contract
evidence remains the exact independently reviewed expanded Check and the
mathematical source review. The checker does not manufacture extra type evidence.

## Findings corrected during review

I reproduced an earlier fail-open case: removing selection TOTAL.allowed_axioms
and every PUBLIC row bypassed the selection-specific type-census checks. The
final code chooses the schema solely from the fixed profile and requires exact
mandatory fields and appropriate value types for every row. The regression for
this downgrade, a missing-public-census regression, and deletion of every
mandatory field in both schemas all pass.

The author also extended direct owned-import freshness to all six suffixes.
The final reviewed version includes the raw/absolute path correction described
above and compares the complete checkpoint pin, including head_sha, in both
producer metadata and any fetched checkpoint receipt.

No proof source or frozen execution control was changed by these review-tool
corrections.

## Acceptance limit

This PASS applies only to the reviewed checker and its documented external
authentication procedure. A real artifact must still be downloaded, authenticated
and checked. Any schema or path discrepancy in a real run must be investigated
against the immutable driver/wrapper sources and authentic receipt bytes. A
review-tool correction must be recorded and reviewed without weakening the
original mathematical contract or altering frozen proof bytes.

An accepted execution-evidence result must still be combined with independent
mathematical and original-action source review. This tool review makes no
unconditional Jain-conjecture, broader compactification, collar or breaking claim.
