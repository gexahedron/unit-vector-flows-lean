# One-action trine publication handoff

This is a local staging tool, not an acceptance decision. The reviewed implementation is frozen at `promote_one.py` SHA256 `39adbd12de0693c4da47278081982d1ab866cbe8c899fe95b58a60f062f6a479`, using registry SHA256 `c73d82eae9a0065f518c8c04ffa752a6e54c6bbf2af8356696ca48145a66091e`. It has no network or Git write operations. All supplied review templates remain **PENDING**. The successful **ACCEPTED** staging path has not been executed.

The working bundle is `/tmp/trine_publication_mechanics_6e3577`. Its small, byte-identical handoff copy is `/workspace/scratch/6e35771f3037/reviews/selection_review/trine-publication-mechanics`. Large materialization maps, source snapshots, and published baseline bytes remain under their existing `/tmp` snapshot directories.

## Immutable prepared baseline

The completed baseline is `/tmp/trine_blueprint_e097fe1_6e3577`, pinned to main `e097fe1a06337aacb53f999801ffe114b7fec07a`.

| Record | SHA256 |
| --- | --- |
| `snapshot-provenance/baseline-verification.json` | `ebc3044b24ace99353f372a1ce4e20cc9ee4c66eaa986d810c5641bf1c52792c` |
| `snapshot-provenance/materialization.json` | `02f049e21e16beca0e4da5658821d3c506f5cea02112044e8044c65cb4ed4d8c` |
| `snapshot-provenance/changed-source-manifest.json` | `a8209bd41eaea6edd58f19a57562d952a68781429e0be7ecc0dbd2a51d5443b4` |
| `snapshot-provenance/published/manifest.json` | `d7f1daabde33c446b6c959bfd08dcfde177dd22dd4dde516f3fd394b908f5e99` |

Normal `python3 blueprint/build.py` passed on 9,017 verified inputs and 2,369 source fingerprints. The result has 791 nodes, 2,312 dependency arrows, and 560 proved / 228 open / 3 conditional actions. All three of our trine actions remain Open. The old 35b9 and 96e31a snapshots, frozen layout, archive, and original `publication-required-sources.json` were preserved. Exact published bytes were saved before the builder ran; the regenerated index differs only in its generated timestamp.

**This is a fixed preparation baseline, not a claim that main is still at e097fe1.** The last authenticated read was main `f7957dff1832627f4876ca9f15a275403b7af594`. Its delta also contains later peer proofs and acceptances, including NativeStripChainConvergence, NativeBreakingFaceParameterLimit, and relative-continuation evidence. Before actual promotion, re-fetch main and coordination, materialize a new independently verified baseline, and bind compatibility review and acceptance to that new commit. Do not copy e097fe1 metadata over later peer work. No additional build was run merely for the f795 coordination paragraph.

The helper cannot discover remote freshness. `--expected-main` checks an externally supplied immutable pin; it does not authenticate that the pin is the latest main.

## Exact actions and execution pins

Each invocation accepts exactly one of these complete original action IDs:

| Action suffix after `ordinary-low-dimensional-compactification--` | Reviewed mathematical package | Actual compiler checkout | Public heads |
| --- | --- | --- | --- |
| `trine-equation-passage` | `e0c3591d69ed3b004d06b60526d035153b4f7655` | same | 4 |
| `trine-compactness-selection` | `49007d9d917813ecb02bab076f95806765472c1f` | same | 17 |
| `trine-index-two-breaking` | `4fe6c4d17317153836fca57d25b9fa157101e94f` | `46f2574f762ab1a9e8383428955e9bc66b640f3f` | 16 |

The third execution pin adds only its validation wrapper to the mathematical package. Never label that execution as having checked out 4fe6c4d. The registry fixes all 20 owned Lean/CONTRACT/manifest byte hashes, pinned source-review Git blob identities, manifest roots/audits, exhaustive-origin audit headings, original contracts, and the five exact inherited selection source hashes required by breaking.

Equation passage and selection can be promoted independently once accepted. Breaking must follow selection's merge: its original predecessor must be proved on the selected main baseline, and the five inherited selection files must match the registry exactly. Each publication uses one manifest and one original action. Immutable validation branches and their historical pins stay intact.

## Acceptance boundary and schema

Independent reviewers must authenticate the producer run, artifacts, source pin, compiler receipts, exhaustive audits, and original mathematical contract **before** issuing acceptance. The helper does not establish reviewer identity, prove artifacts authentic, or replace that review. `reviewer != implementationAuthor` and `decision = ACCEPTED` are checked attestations, not authentication.

The `--acceptance-sha256` value must be supplied through that independently authenticated review. Do not manufacture this trust boundary by calculating a hash of an untrusted artifact and passing it back to this helper. The script binds already accepted evidence and source bytes to one publication candidate.

The envelope uses `schema: trine-publication-acceptance/v1` and requires:

| Fields | Required meaning |
| --- | --- |
| `decision`, `action` | `ACCEPTED` and exactly one registered original action |
| `sourceCommit`, `proofSourceCommit` | Actual executed checkout and reviewed mathematical package, respectively |
| `baselineCommit`, `contractSha256` | Exact new main baseline and original contract digest |
| `ownedFilesSha256` | The exact registry source/CONTRACT/manifest map |
| `evidenceRoot` | Literal `accepted/` in the resulting publication |
| `compilerReceipt` | `{path, sha256}` for a report with `records` covering exactly the owned implementation/Audit/Check roots |
| `reviews` | Exactly `originalContract`, `artifact`, and `compatibility`, each a hash-bound reference |
| `publication.evidenceSummary` | Final accepted evidence summary, without pending placeholders |
| `publication.sourceChecks` | Actual theorem path, declaration, verified source line, and material hypotheses |

All three independent reports use `schema: trine-independent-review/v1`, `decision: ACCEPTED`, a nonempty independent reviewer, exact action and both source pins, original contract digest, and exact reviewed file map. Their specific obligations are:

- **Original contract:** the complete unchanged action, same selected witnesses, and compiled expanded consumer. Source review alone cannot make `expandedConsumerCompiled` true.
- **Artifact:** exact source pin; fresh warning-as-error compilation of every owned root; stable inputs/imports; complete output parts; exhaustive module-origin census, required public heads, and only the standard three axioms. Include the exact compiler receipt hash, executed audit declaration count, audit transcript references and marker, and authenticated producer repository/run/attempt/workflow commit+hash/artifact identity+hash/checkpoint identity+hash.
- **Promotion compatibility:** exact new baseline commit; reviewed inherited source closure and SHA256 map; exact `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` hashes; and `publicationCIRequired: true`. State whether the map is an actual compiler import closure or a static import closure supplemented by required fresh publication CI.

Fresh compiler records must provide the exact module and source hash, `status: passed`, `exit_code: 0`, `inputs_stable: true`, command containing `-DwarningAsError=true`, `-o`, and `-i`, import/output fingerprints, and owned `.olean` and `.ilean` outputs. Any normalization from the actual artifact must preserve the evidence faithfully and itself be independently reviewed; missing receipt facts must not be inferred or filled in.

### Shared evidence-root convention

**Every** acceptance/review/log/support `path` resolves relative to one `--evidence-dir`, including references appearing in nested reports. Paths never resolve relative to the report's own subdirectory. Referenced `.json`, `.md`, and `.log` files are copied verbatim to `<action-evidence-prefix>/accepted/<path>` and rechecked there. The envelope is copied to `<action-evidence-prefix>/acceptance.json`; its `evidenceRoot: accepted/` identifies that common root. External URLs are informational references, not copied/hash-verified local evidence unless also supplied as a `{path, sha256}` support reference.

## Commands

The existing `templates/<action-suffix>/` directories contain four **PENDING** examples per action: acceptance, original-contract review, artifact review, and compatibility review. They currently bind the e097fe1 baseline. Regenerate or independently rebind them after the final baseline refresh; never change only their decision flags.

Generate a new pending envelope from a verified refreshed baseline:

```sh
python3 /tmp/trine_publication_mechanics_6e3577/promote_one.py template \
  --action ordinary-low-dimensional-compactification--trine-equation-passage \
  --baseline /tmp/EXACT_REFRESHED_BASELINE \
  --output /tmp/NEW_REVIEW_DIRECTORY/acceptance.json
```

After authenticated independent acceptance, run the preflight with the actual externally reviewed paths, commit, and hash:

```sh
python3 /tmp/trine_publication_mechanics_6e3577/promote_one.py prepare \
  --action ordinary-low-dimensional-compactification--trine-equation-passage \
  --baseline /tmp/EXACT_REFRESHED_BASELINE \
  --expected-main EXACT_REVIEWED_MAIN_COMMIT \
  --source-dir /tmp/EXACT_ACCEPTED_SOURCE_SNAPSHOT \
  --evidence-dir /tmp/AUTHENTICATED_SHARED_EVIDENCE_ROOT \
  --acceptance /tmp/INDEPENDENTLY_ACCEPTED_ENVELOPE.json \
  --acceptance-sha256 INDEPENDENTLY_SUPPLIED_ACCEPTANCE_SHA256 \
  --output /tmp/NEW_ABSENT_ONE_ACTION_STAGING_DIRECTORY \
  --check-only
```

Repeat the same command without `--check-only` to stage the candidate after preflight passes. Both modes require complete genuine acceptance. The tool copies independent bytes, changes only that action's status/files/evidence and corresponding catalogue/audit data, adds exact accepted source/evidence fingerprints, and invokes normal `python3 blueprint/build.py`. It checks the complete staged file inventory, full milestones object, peer records, source fingerprints, frozen/archive bytes, and exact one-manifest scope. Symlinks, special files, unexpected generated files, and Python bytecode are rejected.

The output is a new candidate directory and a sibling `*.publication-receipt.json` in state `PREPARED_FOR_REVIEW_NOT_PUBLISHED`. The receipt gives exact changed paths and before/after hashes. Review that delta; create a clean one-action branch from the same current main pin; copy only its reviewed changed files; run main's required CI. Do not copy old session wrappers or push workflows: main already owns fresh namespace seeding, and copying the old wrapper would double-seed. If main advances, refresh and re-review compatibility before publication. This helper performs none of the Git steps.

## Refresh helper and compatibility record

`refresh_baseline.py` documents the small-delta materialization used successfully for e097fe1. It consumes authenticated `main-delta.json` and `fetched-payload.json`, reconstructs full JainFirst/blueprint subtree IDs, preserves the old snapshot, saves pre-build published bytes, and runs the normal builder. Its current payload format is UTF-8 text with Git blob checks. The newly observed main delta includes binary evidence archives; a subsequent refresh must obtain their exact bytes through a byte-preserving materializer rather than converting those archives to text. The existing helper fails blob validation if bytes are altered. No later-main refresh is claimed by this handoff.

The original external source inventory remains `/workspace/scratch/6e35771f3037/reviews/selection_review/publication-required-sources.json`, SHA256 `a008fbdb350df84efd7a9af3ae4568f22355b42356e1e4a76c8841ad5adb8343`. It is a historical blueprint-citation inventory, not an import closure.

`compatibility-observation-e097fe1.json` preserves the exact inherited proof-body change in `JainFirst/Floer/UnaryStripExpandedEvaluation.lean`. The static recursive traces from our exact Check roots did not reach that module (1,322 / 3,641 / 3,643 project modules visited; no missing project source). That is static evidence, **not an actual compiler import receipt**. The earlier assertion that inherited source was unchanged applies only through main 0dfccf8; do not extend it to e097fe1 or later main. Actual compiler import receipts and current-main CI remain separate gates.

The source/paper correspondence report is pinned at commit `db9a69bf5582da2fc077c6d5928e7cee9506b5cf`, path `blueprint/evidence/trine-validation-6e3577/reviews/trine-three-packages-paper-correspondence.md`, SHA256 `bd35f9f7768a1e13750cbdd6a89299ca8d599f6f0983b9ac9b46ea0c5b1be7b7`. Preserve its compilation-pending qualification. Lean input is the positive end and output the negative end; the manuscript's `x → y` uses `x` negative / `y` positive. This naming dictionary does not establish differential matrix or weight-sign correspondence.

## Verification actually performed

`refusal-verification.json` records eight passing bounded checks: missing acceptance; PENDING acceptance; header-only acceptance without evidence; wrong executed source pin; incorrect externally supplied acceptance hash; exact staged file census; rejection of extra files/bytecode; and rejection of staged symlinks. The first cases refuse before staging; inventory cases use temporary fixtures. Actual protected baseline metadata, index, and frozen files remained unchanged. This is intentionally not an end-to-end accepted-promotion test. No action was marked proved, no proof source was changed, and no GitHub write was made by these mechanics.
