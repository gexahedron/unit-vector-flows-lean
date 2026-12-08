# Trine validation records — session 6e3577

These records preserve the completed independent source/control reviews and the exact offline evidence checkers. **Equation-passage fresh Lean execution and its exhaustive audit have passed; full independent artifact acceptance and mathematical publication are still pending.** This branch does not promote a mathematical action.

## Immutable proof sources

| Action | Proof source |
| --- | --- |
| Local-S equation passage | `e0c3591d69ed3b004d06b60526d035153b4f7655` |
| Common local-S compactness selection | `49007d9d917813ecb02bab076f95806765472c1f` |
| Same-profile local-S index-two breaking | `46f2574f762ab1a9e8383428955e9bc66b640f3f` |

The first two sources are checked by [run 47903016041](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47903016041), attempt 1, with reviewed workflow SHA256 `b299372b18c7348c60474a12a32e768a44e9e2e5d4f67001021fba3de9ec37b9`.

The third source is queued in [run 47909630684](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47909630684), attempt 1, with reviewed workflow SHA256 `303901c3ae7b127a081c88b9a4f406b211e761b1d4020de21c178a16a017406f`. It descends from the exact retained-selection source and uses that fixed comparison base. The non-cancelling helper queue preserves the first run's progress before this one starts.

[Helper PR #96](https://github.com/gexahedron/unit-vector-flows-lean/pull/96) is validation-only and must not be merged. Actual executed-workflow commits, event commits and checked-out proof commits have distinct roles; obtain them from authenticated run/job logs and GitHub records, not from an evidence archive.

## Reproduction

Run these commands from this directory. The 25 tests are synthetic rejection/consistency tests for the review tools, not Lean proof execution:

```bash
python3 -m unittest -v test_evidence_review.py test_breaking_evidence.py
```

After authenticating a completed run and successful exact matrix job, download its small source-pinned evidence artifact. Supply the artifact digest and actual executed-control identity independently in the context JSON. Do not download the multi-gigabyte dependency checkpoint for this review.

```bash
python3 review_trine_evidence.py equation-evidence.zip \
  --profile equation-passage --context equation-context.json \
  --upstream-sources upstream-reviewed-sources.json \
  --output equation-evidence-review.json

python3 review_trine_evidence.py selection-evidence.zip \
  --profile compactness-selection --context selection-context.json \
  --upstream-sources upstream-reviewed-sources.json \
  --output selection-evidence-review.json

python3 review_trine_breaking_evidence.py breaking-evidence.zip \
  --profile index-two-breaking --context breaking-context.json \
  --upstream-sources upstream-reviewed-sources.json \
  --output breaking-evidence-review.json
```

The context keys are `repository`, `source_commit`, `run_id`, `run_attempt`, `run_status`, `run_conclusion`, `job_conclusion`, `artifact_sha256`, `control_commit`, `control_blob_sha`, `event_commit`, and `workflow_ref`. The source/control values must match the fixed reviewed profile. The run must be completed and that exact proof job successful.

The upstream map has 2,313 independently reviewed entries and SHA256 `a008fbdb350df84efd7a9af3ae4568f22355b42356e1e4a76c8841ad5adb8343`. It supplements the fixed profiles without overriding them.

The checkers verify all six fresh output parts, original source bytes, exact compiler/configuration, stable source and compiled-input inventories, actual owned-import freshness, complete actual-origin axiom census, public declarations, the expanded original-contract Check, and workflow/run/artifact identities. Recursive axioms must be confined to `propext`, `Classical.choice`, and `Quot.sound`.

An integrity/audit pass must be combined with the independent mathematical and original-contract source reviews. Breaking also awaits acceptance of the common selection action. Publication will use separate clean one-action branches from current main, retaining these immutable validation identities and preserving peer changes and the frozen blueprint layout.

## Manuscript correspondence

The [paper correspondence report](reviews/trine-three-packages-paper-correspondence.md) maps all three exact pins to Section 3 and the common-weight/native-chart portion of Lemma 5.6. It records the genuine concentration-free selected-profile prerequisites and the remaining disc-boundary, gluing and count arguments. It also documents the endpoint dictionary: paper `x` at negative infinity is Lean `output`, while paper `y` at positive infinity is Lean `input`. The scoped analytic statements are consistent; no manuscript amendment is indicated. This source comparison is not compiler or acceptance evidence.

## Reviewed publication preparation

The `preparation/` directories preserve the independently reviewed one-action publication mechanics, byte-preserving baseline materializer, and equation-cache export fallback. These are preparation records, not active workflows or acceptance decisions. They make no mathematical source or status change. Pending acceptance templates remain pending. The exporter is stored below this evidence directory and has not been installed in `.github/workflows` by this records commit.

At this checkpoint, equation job `146920592195` has completed successfully, while selection job `146920591674` is still compiling and the original breaking run is queued. Preserve helper PR 96 unchanged until that original queued run has begun. Publication acceptance must use a freshly authenticated completed run, independent artifact and original-contract review, a current-main compatibility review, and the repository's required fresh publication CI.

The cached equation fallback constants are frozen preparation. The preferred final export will use the completed selection producer after its actual job and artifact identities are known and independently reviewed. A dependency checkpoint never grants proof acceptance.

## Preserved equation execution archive

The [equation archive](archives/equation/README.md) now preserves the exact 7,014,421-byte producer ZIP as 27 verified binary parts, together with its pinned manifest, historical source provenance, and the repository's unchanged reconstruction helper. Its SHA256 is `60777d0dc86b43152459c857f9cd73e7b52215af8244e666cea69ea6efb62708`. The logical `evidence.zip` is reconstructed from the parts; it is not a directly stored ZIP file.

This preservation does not change the pending acceptance state. See the archive README for the original run/job/artifact identities and the exact reconstruction command.

## Publication warming and exact-text transport preparation

The reviewed `preparation/publication-warm/` template and control, independent review, and historical verification receipts are preserved here. They are **PREPARED_NOT_EXECUTED**: all 27 real execution pins remain unresolved. These files are evidence-directory records, not installed workflows.

The `preparation/text-transport/` directory preserves the frozen Python delta producer, pure JavaScript SHA256 and receiver helpers, and bounded verification records. Its [backup notes](preparation/text-transport/BACKUP-NOTES.md) explain relocated review references and the exact external fixture required for reproduction. The small saved delta is test-only; no baseline or mathematical source is changed by this backup.

## Fixed baseline and remaining proof frontier

The `preparation/published-output-seed/` helper and its bounded fixture receipt are preserved alongside `preparation/baseline-ed7334d/`, which records its successful single normal-builder integration at fixed main `ed7334d047a4842a17edac0e66e03afd1fc0381c`. This materialization preserved the prior snapshots, frozen layout, all peer statuses and the three Open trine actions. It is a historical baseline, not a claim that main has stopped advancing.

The `preparation/equation-publication/` records identify the exact source snapshot and verbatim raw receipts prepared for independent equation review. Their decisions remain pending; no accepted promotion was performed.

The [follow-on frontier report](reviews/trine-follow-on-frontier-14d8688.md) uses later fixed main `14d8688c2dcaab23c9959b73172c99b2fc418b85`. It distinguishes accepted peer results, occupied actions, and the substantial unclaimed completed-disc-section construction. Its three-action acceptance scenario is explicitly counterfactual, and the minimal-disc branch remains necessary. Re-read coordination before any new reservation.

## Refreshed fixed main baseline

The `preparation/baseline-aaf01c4/` handoff records the single successful normal blueprint build at fixed main `aaf01c43ca63b21e95af8a01821eac88ffa60331`, its exact authenticated tree and preservation census, and the separate equation source-compatibility observation. It preserves all peer changes and earlier snapshots: 791 active nodes, 2,312 dependency arrows, 569 proved / 219 open / 3 conditional, with our three trine actions still Open. All 1,319 inherited equation sources and the compiler/package configuration match the immutable proof source. This remains static source evidence supplemented by required fresh publication CI, not acceptance or a claim that main has stopped advancing.

The [disc-gauge wording observation](reviews/disc-gauge-peer-contract-observation-aaf01c4.md) checks the peer clarification against the unchanged original statement and actual gauge theorem. Its normalized node, scale and relative-centre conditions were already in that statement. The separate disc-face building construction remains Open. No peer action or manuscript is edited by this records update.

## Completed producer observations — 8 December (UTC)

The original validation run 47903016041, attempt one, completed with conclusion `cancelled`. Its equation-passage job 146920592195 completed successfully; its source, artifact digest, authenticated log and executed workflow are unchanged. Selection's dependency step was cancelled and its fresh checks did not run. These completed metadata are preserved in [the equation completion observation](execution/equation-attempt-one/authenticated-completion.json).

The frozen full equation checker was invoked locally only after completion was authenticated. The workspace then disconnected before a result could be collected. That invocation has an **unknown result**. A read-only hosted replacement is being prepared using the unchanged checksum-pinned checker, original 2,313-source map and exact original archive. Mathematical acceptance and current-main compatibility remain pending.

The temporary cache workflow in draft PR106 completed successfully as run47961309336, job147124106689, including its explicit actual-cache confirmation step. [Its authenticated completion metadata](execution/standard-publication-warm-47961309336/authenticated-completion.json) bind the successful run, job and bounded provenance artifact. Independent inspection of that provenance remains pending; neither the failed standard checkpoint producer nor this successful cache workflow establishes a theorem. All three original action statuses remain Open.
