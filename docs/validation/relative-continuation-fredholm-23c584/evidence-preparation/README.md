# Historical 42-root procedure

This document records the original 42-root preparation. The current disabled
controls use the exact expanded scope in [SCOPE43.md](SCOPE43.md), the revised
receiver, and `expected-43-root-audit-heads.json`. The historical counts, source
and recipe identities below cannot authorize the 43-root contribution. All
unchanged transport, complete-record and provenance requirements continue to
apply through the revised executable.

# Disabled final Fredholm evidence-verification procedure

This directory prepares the read-only evidence review for action
`continuation-analysis--parameter-fredholm`. It is not a build receipt, an
acceptance decision, a workflow trigger, or a blueprint update. No successful
final producer is bound. The request template deliberately has `enabled: false`
and null run, job, and artifact identifiers.

The reviewed mathematical source is
`fd6d312d7574d9ef5c8532fa1b9627aed85caa37`. Its contribution contains 36
implementation roots and six audit roots, all 42 of which must be freshly
compiled. The reviewed preparation recipe is
`17156ff8a8e00435ff84b5614b74412c3c4828e5`; its only change relative to that
proof source is the dedicated validation workflow. A later dependency-cache
repin or a concrete compiler repair requires its own reviewed binding. Do not
silently substitute a newer branch head.

## Prepared inputs and provenance

- `verification-request.template.json` pins the 49 reviewed source/configuration/
  controller files, the explicit manifest, compiler identity, complete audit
  formats, bounded transport policy, and fields that remain to be filled.
- `expected-42-root-audit-heads.json` is the independent inventory supplied by
  the claims reviewer, preserved byte for byte. Its SHA256 is
  `beb2ebab69e54e4fadafb865bbb578f73ffacb5eed845f342bfa78b8d72dc8e1`.
- The accepted compact-escape receiver at
  `ed70506ce7292cbe8a8c23aa5838a1894a6c48b2`,
  `tools/lean/compact_escape_evidence_23c584.py`, Git blob
  `2b73d8282c172f5bd4bc69d0235ec4f8fd0d020d`, is the implementation pattern.
  Reuse its authenticated provider binding, token-free artifact redirect,
  streaming archive/member hashes, and receipt checks. Its fixed two-root scope
  and single-line type parser do not describe this 42-root contribution.
- The unchanged controller is `tools/lean/ci.py`, blob
  `e54aab6a61d786c96d0ea94301f92240e4296ae5`; it implements both checkpoint
  transport and fresh compilation. There is no separate `checkpoint.py`.
  The unchanged process gate is `tools/lean/lean_gate.py`, blob
  `6ca3bf0ddf9629f721a4c1c494534d33da641d4b`.
- The final independent source and import review is the documentation-only
  commit `a01e7dd1bac31ac3112c1009046e0206896bbe23`, a child of the reviewed
  proof source. Its four exact file blobs are listed in the request template.

This preparation is a procedure and data template. It installs no executable
workflow and changes no Lean source, controller, active claim, or status.

## 1. Bind one completed provider before verification

Create a reviewed copy of the request, leaving this disabled template intact.
Fill the actual repository, run ID, attempt, job ID, workflow ID/path/source
commit/blob, compiled checkout, artifact ID/name/size/digest, and checkpoint
bindings from GitHub's authenticated API and the exact producer's receipts.
Do not infer identity from a branch name, successful badge, artifact label, or
the most recent attempt.

The read-only receiver should have only `contents: read` and `actions: read`,
no persisted checkout credentials, and no Lean invocation or cache restore.
Keep the GitHub token only in the authenticated API request; never forward it
to a signed artifact download URL. Pin any executable receiver itself and
independently review it before a trigger. No trigger is authorized by this file.

Authenticate the exact attempt endpoint and enumerate its jobs, with pagination
when required. The selected job must belong to that attempt, repository and
run, have the expected name `lean`, and be completed successfully. Authenticate
the run/workflow source, push event and validation branch. Require success of
the source-pin step, the explicit plan step, and `Incremental build and scoped
fresh checks`. Bind the artifact to that exact run and attempt: its name is
`lean-checkpoint-<attempt>`, its provider metadata identifies the run/head, and
its checkpoint producer fields independently identify the attempt. A later
attempt must not silently replace the selected attempt's job.

The final recipe should retain the reviewed proof parent and permit only the
dedicated workflow delta. Verify that every one of the 49 pinned files agrees
byte for byte between the reviewed proof and actual checkout, recomputing Git
blob IDs and SHA256 hashes from fetched raw bytes. Preserve the full source
files, including definition bodies, plus the workflow and manifest. Check the
source-identity receipt against these independently obtained bytes. If proof
sources, their contract, compiler, controller, or configuration changed, stop
and request the corresponding source review and fresh binding; the old pins
are not a waiver.

## 2. Authenticate the entire checkpoint without restoring it

Perform this work on an isolated hosted runner. The multi-gigabyte provider
artifact does not need to be transported through a connector or restored into
a local or shared cache.

Use the reference receiver's no-redirect authenticated API request to obtain
the download redirect. Require an HTTPS location, remove credentials, stream
the complete ZIP to an isolated temporary file, and verify its exact provider
size and SHA256. Impose the request's maximum transport size in addition to
the exact provider size. Never print signed URLs or credentials.

The ZIP must contain exactly `checkpoint.tar.gz` and `checkpoint.sha256`, with
no duplicate entries. Bound the checksum text, require the expected filename,
and bind the inner digest and size to the reviewed producer receipt or to
values derived from this already authenticated ZIP and then recorded explicitly.
Do not trust an unauthenticated checksum fetched from an unrelated run.

Stream the inner archive, hash every compressed byte including bytes buffered
past the final member, and compare the complete digest and length. Require the
first regular member to be `checkpoint.json`, with the pinned schema and a
bounded complete JSON body. Reject duplicate JSON object keys as well as
duplicate archive names. The marker must have a well-formed file-to-SHA256 map.

For every listed member, read its entire body in bounded chunks and verify its
SHA256. Reject absolute or noncanonical paths, dot/dot-dot components, backslashes,
links, devices and other nonregular entries. Permit only the expected ABI cache
namespace and the one selected run-progress namespace. Verify exact equality
between observed member names and the marker inventory plus the marker itself.
Check file counts and all aggregate size limits. A cache member can be discarded
after hashing; it must not be skipped merely because it is not selected for
the readable evidence packet.

Never use `extractall`, invoke any artifact content, or write cache paths.
Retain only the authenticated metadata, complete required receipts/logs, raw
audit spans, decoded records, source files and verification output. Hash owned
binary outputs directly from the archive and record their hashes without
duplicating all of their bytes. The authenticated original checkpoint remains
their byte-level reference.

The unchanged checkpoint schema is `jain-lean-checkpoint-v1`. Require the
marker's source commit and producer repository/run/attempt/event/SHA/workflow-SHA
to match the selected producer. Require the exact compiler/configuration
identity, Linux/x86_64, and the recomputed ABI key. The controller's ABI formula
is SHA256 of Python `json.dumps(identity, sort_keys=True)`, truncated to its
first 32 hexadecimal characters. Preserve all identity fields, including Lean
and Lake versions; do not reconstruct an incomplete identity with the same label.

## 3. Check the explicit scope and all fresh receipts

Read complete `plan.json`, `summary.json`, `strict-results.json`, and
`strict-inherited.json` from the one authenticated run-progress directory.
The plan must identify the actual compiled checkout, the original action,
exactly the sorted 42 expected roots, the six audit modules in manifest order,
`base = null`, `comparison_base = null`, `whole_project = false`, and
`changed_paths = []`. Source hashes must agree with the 42 independently
verified source files. This is the explicit-contribution/no-base route; an
unrelated multi-manifest default PR plan does not qualify.

Require `summary.plan == plan`, exact compiler identity, exit code zero, and
status `strict-roots-passed-review-required`. The summary's acceptance field
remains `none`; the controller intentionally does not decide mathematics.

The strict results must contain exactly one successful record for each of the
42 roots, with no extras, omissions, duplicate modules or blocked records.
Do not require record order to equal the sorted plan order: the unchanged
controller compiles in dependency order. Verify dependency order from each
record's fresh owned inputs. Every record must have exit code zero,
`inputs_stable: true`, the exact source and native compiler SHA256, complete
invocation, complete input map, complete output map, and complete raw-log hash.
The strict acceptance label remains
`compiler-results-only-independent-audit-review-required`.

Verify both recorded compiler command forms, exact source and output paths in
this run, `-DwarningAsError=true`, `-j1`, and the reviewed memory cap. The
process gate delegates to the pinned real compiler without weakening proof
options; its own duplicate admission flags do not replace the strict receipt.
Bind absolute producer workspace/state/compiler paths before comparing commands;
do not allow a prefix inferred from an arbitrary record to authorize a different
run's outputs.

For each root, verify the authenticated bytes of its full raw log and every
reported fresh output, including required `.olean` and `.ilean` files and
any private/server/IR companions. Its output names must have that root's exact
basename followed by a dot, in the selected fresh namespace. Require the complete
checkpoint fresh-output inventory to equal the union of the 42 output maps.
A successful incremental build alone does not satisfy this section.

## 4. Prove that owned outputs were not inherited

The inherited receipt must name exactly the 42 planned roots, report stable
inputs, and retain its `dependency-progress-only` acceptance label.

Inspect every `borrowed` entry. Both its fresh destination and its cached source
must be canonical expected paths. Exclude every owned root's entire
`basename.*` family, not just `.olean`. For each remaining borrowed dependency,
retain its destination/source/hash record and bind its cached source bytes to
the authenticated checkpoint where the controller includes them. Any unsupported
path mapping is an explicit limitation, not a hash-only claim of provenance.

Inspect every imported artifact in every strict record. If its module basename
belongs to any of the 42 owned roots, its path must be in this run's fresh
namespace and its digest must equal an already verified earlier output for
that module and companion. Reject an owned import from the incremental cache,
a different run, a borrowed link, or a future output even if its digest happens
to agree. For each audit, additionally require the fresh `.olean` of each of
its declared implementation origins in its input map.

Preserve all dependency hashes and stability receipts. Map project borrowed
inputs to their checkpoint cache members where supported, and state the actual
coverage. Do not label arbitrary matching digest values as exact path provenance.
The reference receiver did not reinstall or independently recompile the pinned
compiler distribution, and this verifier should not imply that it did. Only
owned roots are required to be freshly rebuilt; unchanged dependency caching is
intentional.

## 5. Parse the six complete audits

Use the full per-root audit logs, never the incremental console excerpts,
a browser's visible prefix, or the capped diagnostics packet. The exact auditor
source blobs are part of the 42 source pins. They enumerate declarations by
the kernel environment's actual module index, with full/private visibility;
their loops recursively check every discovered declaration's axioms.

| Audit | Origin checks | Required checks | Record format |
| --- | ---: | ---: | --- |
| RawSectionAudit | 1 | 12 | JSON AXIOMS, ORIGIN, SUMMARY; required_type is full Expr repr |
| CompactAudit | 16 | 1 | JSON AXIOMS and SUMMARY; text ORIGIN; complete multiline TYPE message |
| MovingAudit | 15 | 29 | JSON AXIOMS, ORIGIN, SUMMARY; required_type is full Expr repr |
| CompactSelectedAudit | 1 | 5 | JSON DECLARATION and ORIGIN; full rendered types |
| CompactCylindricalAudit | 1 | 3 | JSON DECLARATION and ORIGIN; full rendered types |
| MovingRegularAttachmentAudit | 3 | 18 | JSON DECLARATION, ORIGIN, SUMMARY; full types and required definition bodies |

This is 37 origin checks covering exactly 36 distinct implementation modules:
RawSection is deliberately audited twice. It is also 68 required-head checks
covering 65 distinct declarations; the three duplicated heads are listed in
the expected inventory and must pass in both audits. Do not deduplicate before
checking each audit's requirements.

Parse only actual complete audit message records, using the exact tags in the
request. JSON strings contain escaped newlines and may be large. Read a complete
JSON object with a bounded incremental decoder; do not split it at a 4KiB,
16KiB or 64KiB diagnostic chunk boundary. For CompactAudit, capture the complete
non-JSON TYPE message, including continuation lines, until the next recognized
audit message boundary. Preserve raw byte offsets, the complete raw span and
its digest. A missing terminator, malformed JSON, truncated record, unexpected
duplicate, or ambiguous boundary is incomplete evidence.

For each audit and origin, check unique names, exact module identity, nonempty
inventory, origin count, declaration count, private count, and exported count
where emitted. Reconcile all summary totals with the actual rows. Retain private
and generated names, not merely public declarations or required names. Require
the union of audited origins to equal the 36 implementation roots. The second
RawSection inventory must agree with the first on names, origins, privacy and
recursive axioms; compare the three duplicated full required types as well.

Every declaration's recursive axioms must be a subset of
`{propext, Classical.choice, Quot.sound}`. Where an auditor emits
`allowed_axioms`, it must be exactly that set. Every reported distinct-axiom
set must equal the observed union. A theorem need not use all three axioms.
Neither an undeclared custom axiom nor `sorryAx` is allowed.

Check all 68 expected names in their specific audits, with their actual origin,
kind and required visibility. Raw and Moving check public visibility in the
pinned auditor but do not emit an `exported` column; CompactAudit checks the
terminal theorem kind/visibility in its source rather than every row. Preserve
that distinction in the normalized report. Do not invent columns or attribute
checks to log fields that do not exist.

## 6. Preserve complete contracts, not only fingerprints

Keep every full raw audit log and every decoded record. For all 68 required
checks, preserve the complete type representation, its format, actual origin,
kind, universes where emitted, raw span/hash and associated source binding.
Keep the three duplicate checks separately and provide a 65-head cross-index.
Fingerprints and brief displayed excerpts are navigation aids only.

Keep every emitted `definition_body` field unabridged. In the active-selector
audit this includes the three required definitions
`select_retainedStageSection`, `RetainedMovingNativeSectionAt`, and
`retainedMovingSection_at_regularMember`. Preserve the full
`NativeSectionChosen` and constructor types; they expose the strengthened
state-Fredholm field. The other existing audits do not emit elaborated
definition bodies. Retain their full pinned Lean source bodies and state this
limitation explicitly; do not manufacture a compiled body or claim it was
printed. No expansion of the Lean proof/audit scope is authorized here.

The raw/Moving `required_type` values use Lean Expr repr, while the newer
audits use rendered expressions. Do not truncate either or replace a type
record with its noncryptographic Lean fingerprint. Reject rendering truncation
reported by the auditor and preserve enough raw content for independent review.
Any excerpt shown in chat must point to its complete file and identify itself
as an excerpt.

The complete candidate source review covers all original compact/moving cases
and the actual active chosen section: its state and real-neck Fredholmness and
the existing identity-face property concern the same selected packet. It does
not prove invariance for an arbitrary independently chosen reference, a numeric
index formula, or positive-neck surjectivity. Review the accepted-run complete
contracts against that scope before recording mathematical acceptance.

## 7. Bounds, outputs, and fail-closed reporting

The request fixes a 12GiB outer/inner compressed transport ceiling, the unchanged
64GiB unpacked-member ceiling, a 32MiB checkpoint marker ceiling, a 64MiB
individual receipt/record ceiling, a 256MiB individual full-log ceiling, and
a 512MiB complete retained-evidence budget. These are preparation limits, not
assertions about the future artifact's size. An independently reviewed increase
can be made before a run. Exceeding any limit during a run produces
`incomplete-evidence`; it cannot produce a truncated acceptance record.

Keep diagnostic excerpts in a separate packet capped at 1MiB, with detection/
capture counts and truncation flags. They may help locate a failure quickly.
They do not establish completeness, fresh compilation, or action acceptance.
The earlier bounded job-log helper remains a diagnostic reader, not this parser.

An eventual complete receiver should write:

- Authenticated run/attempt/job/artifact/workflow and source metadata.
- Archive/member verification inventory, all marker bytes and computed digests.
- The complete plan, summary, strict and inherited receipts.
- All full owned-root logs, parsed audit records, full required type/body
  records, raw spans and their 68-check/65-head cross-index.
- A fresh-output/input provenance report and exact dependency coverage.
- Full pinned source files and original-contract review bindings.
- A small verification summary and a separate bounded diagnostic report.

The summary should distinguish `provider_authenticated`,
`checkpoint_complete`, `fresh_roots_verified`, `audits_verified`,
`required_checks_verified`, `distinct_heads_verified`, and
`evidence_complete`. Only after every check passes may it report
`evidence-consistent; independent mathematical review required`. On failure,
record the exact failed invariant and any missing/oversized paths, preserve
authenticated partial metadata, and report no proof acceptance.

This receiver never mutates the repository or publishes a blueprint status.
The later single-node publication procedure requires the exact accepted source
and complete reviewed evidence identifiers, plus current-main preservation
checks. Those remain separate operations.
