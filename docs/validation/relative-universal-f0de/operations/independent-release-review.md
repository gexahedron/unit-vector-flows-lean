# Independent execution-only review: release generic PR212 queue

Verdict: no source-level scope blocker to the exact operational release candidate, conditional on the immediate group-member/proof-head preflight described below. This is not proof, checkpoint, publication or merge acceptance.

## Exact object

- Commit: `6fc79d63b4bed5baac5040b1ec2bad61408bf422`.
- Tree: `bab5cac3659323d46630ed0677f2b949663633f0`.
- Sole parent: `f37fedbbbe9adba7ea94f8600dd733dfc5bef659`.
- Workflow: `.github/workflows/relative-universal-release-generic-f0de.yml`, Git blob `a3041d9617835cc8ccebcfdf7925af7b965a74f9`, 1,632 bytes, SHA256 `920e7151fbdce67b59f3dbb82bf45917ca19b0813ce40a5e796348a6ca4246f8`.
- Explanation: `docs/validation/relative-universal-f0de/operations/release-generic-pr212.md`, Git blob `dd299482ba684a741409dcf9b7754ff6b377a3a4`, 2,689 bytes, SHA256 `5b53f1bfb7974035ff31a795bbfda9918e53b473948ab71961f0fc278d395a6e`.

I read and hashed the complete two local files, fetched the immutable Git commit and its complete two-file parent comparison, and checked the exact source patches and blob IDs. Both files are additions; all prior main files are unchanged. No release branch or cancellation was created by this review.

## Cancellation scope

All six conditions occur in both workflow-level group selection and cancellation, as well as the completion-job condition: the exact repository; push event; exact release branch ref; branch creation; non-deletion; first run attempt.

Only that conjunction selects `lean-ci-refs/pull/212/merge` and enables cancellation. Nonmatching contexts select a separate group incorporating run ID and attempt, with cancellation disabled. Later pushes and reruns therefore do not reuse the target group. The conditions are applied at workflow concurrency level, not left solely in a job condition that would be evaluated after scheduling.

I independently fetched [.github/workflows/lean-ci.yml at 0ef](https://github.com/gexahedron/unit-vector-flows-lean/blob/0ef1a49f1dea74d2c352736c9ea0cff7a90f1a2b/.github/workflows/lean-ci.yml). Its generic group is `lean-ci-` followed by `github.ref`, so a PR212 pull-request event gives the named target group. Its push trigger is main-only, so creation of the release branch does not itself launch a new generic Lean CI run. The dedicated group `relative-universal-f0de-212` and the evidence-publisher group `relative-universal-original-evidence-publisher-f0de` are different strings and are outside this cancellation.

The [official concurrency documentation](https://docs.github.com/en/actions/how-tos/write-workflows/choose-when-workflows-run/control-workflow-concurrency) supports repository-wide concurrency groups, replacement of a pending member under the default policy, workflow-level concurrency, and conditional cancellation of an in-progress member. The [contexts reference](https://docs.github.com/en/actions/reference/workflows-and-actions/contexts) permits the github context at that level and documents the pull-request ref format and run-attempt string. The candidate uses those documented contexts.

The only job has empty permissions, no checkout, no credential use, no actions, no API call, no input-derived command and no file or artifact mutation. Its sole shell command prints two fixed explanatory lines, under a one-minute job timeout. It does not compile or claim a successful check of the proof source.

## Required activation preflight and race limit

The intended members reported for this source review are obsolete generic run 48510654913 at `2f1e516e6780b93d7bfc86dcec0208c4fb87624d` and pending generic run 48534725015 at `0ef1a49f1dea74d2c352736c9ea0cff7a90f1a2b`. The dedicated proof run is 48534724998.

Those numeric run IDs are explanatory, not executable pins in this workflow. GitHub acts on the group's members at scheduling time. Root must therefore repeat the exact live group-member/head inventory immediately before creating the release branch, confirm that only the intended PR212 generic runs occupy it and the proof head is still 0ef, and hold new generic PR212 triggers during that release. A different current group membership requires reassessment; this review is not authorization to cancel arbitrary future work in the group.

The repository/ref/event/creation/attempt guards prevent accidental broad activation, but they do not turn a mutable concurrency-group operation into immutable run-ID cancellation. The README accurately states this limit. Successful scheduling also does not reserve a worker for the proof or promise when the dedicated job will start.

## Checkpoint and final-gate boundary

The generic workflow has always()-guarded incremental-cache save, portable-checkpoint packaging and upload steps. Their presence permits an attempt to preserve progress during ordinary cancellation; it does not prove that any checkpoint will finish or be exported. The [official cancellation reference](https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-cancellation) describes reevaluation of conditions, process interruption and termination, and a five-minute cancellation timeout. The candidate does not use a force-cancel API.

Any resulting checkpoint must be observed and authenticated before it can be described as preserved or used as evidence. An interrupted or canceled generic run is not a successful compiler check. This operational action neither changes the accepted six-origin verdict nor accepts the seven-origin candidate. It cannot satisfy or waive a required final merge check. The original artifact/type/origin/axiom gates for the dedicated proof and the original-byte verification of the separate publisher remain unchanged.

The branch is an operations-only trigger and is not intended for merger into the proof branch or main. Root should retain the actual cancellation/run outcome and any observed checkpoint receipt with this review.
