# Independent review: bounded manual checkpoint restore for continuation class work

Reviewer: claims_audit.
Date: 2026-12-10.
Decision: source change approved conditionally on the separately required artifact provenance, compatibility, coverage, destination-collision and disk review. This is not proof/build acceptance.

## Exact candidate

Path: `.github/workflows/lean-ci.yml`.
Existing main workflow blob: `9ae847d0cc08a1533d60d6142f45d3f0e6aecfac`.
Proposed workflow blob: `487d9d2304ec1a593f5be8b697cb81ac9ca43fa6`.

The complete candidate is identical to existing main except for the single `if:` line on the already existing pinned full-dependency checkpoint restore step. The reviewed new line is:

```yaml
        if: ((github.event_name == 'pull_request' && (github.head_ref == 'codex/continuation-equation-source-440d' || github.head_ref == 'codex/continuation-coherent-core-source-440d' || github.head_ref == 'codex/continuation-level-class-b88d')) || (github.event_name == 'workflow_dispatch' && github.ref_name == 'codex/continuation-level-class-b88d' && inputs.contribution == 'ci/lean/contributions/continuation-level-class-b88d.json')) && steps.plan.outputs.has-roots == 'true'
```

This supersedes the earlier PR-only candidate `d70a31000743b6461eb150a0e510c425714a2e06`. Its transport/controller analysis is preserved in review blob `ca149b4d79a8ea82aca2b1d97aebf27821520809`; the earlier warning that manual dispatch is excluded is superseded by the explicit manual clause here.

## Boolean scope

The whole condition still requires a successful nonempty plan. It permits:

1. The original two named 440d pull request branches, with their original event restriction unchanged.
2. Pull requests from the existing `codex/continuation-level-class-b88d` head branch.
3. Manual dispatch only when both the exact branch name and exact contribution-manifest path match this contribution.

Other manual branches, manual dispatches without the exact contribution input, other pull request branches, push events, and empty plans do not gain access to this restore step. No branch is renamed. The existing concurrency group and cancellation policy are unchanged.

The manual guard checks the manifest **path**, not a content hash. The checked-out commit, reviewed manifest contents and planned source digests must therefore remain bound in the executable evidence. This review does not authorize an arbitrary later replacement of that manifest.

## Fresh-root and audit preservation

The existing workflow turns a nonempty contribution input into `--contribution` and `FRESH=true`. The unchanged common planner reads that manifest and appends every implementation root and explicit audit module. Optional module inputs can add roots; they cannot subtract the manifest roots or its audit. The unchanged controller rejects fresh mode without explicit audits.

The normal Lake build still runs with warning failure enabled, and then the strict phase compiles all planned owned roots in a private namespace excluding their inherited outputs. Source and imported companion artifact hashes are checked for stability. No cache receipt is treated as mathematical acceptance.

The contribution-manifest restriction is therefore sufficient to make this manual cache-restoration allowance compatible with the intended fresh source/audit route. Final results still require independent review of the exact source checkpoint and emitted audit.

## Unchanged artifact authentication and restore

The candidate changes no executable restore code. The exact artifact, outer ZIP byte count and SHA-256, authenticated inner checksum, common restore invocation, inventory validation, compiler/configuration identity comparison, per-file hashes, source-path exclusion and destination-conflict rejection remain identical to main.

The controller source reviewed is `tools/lean/ci.py`, blob `e54aab6a61d786c96d0ea94301f92240e4296ae5`. It restores only authenticated cache/progress files and uses ordinary Lake dependency tracing afterward. Archive executable permissions are not imported when writing staged regular files. It does not modify repository source or weaken the compiler.

This review did not download and rehash the large artifact. The build agent's independent provenance/identity/coverage check remains necessary. The current review also does not waive a common-restore conflict or disk failure.

## Operational scope

Using the existing manual branch-ref concurrency group can allow this current contribution's fresh build to proceed separately from an older PR-ref warmer. That follows from the unchanged existing group expression; no concurrency rule, cancellation policy or old build is altered by this candidate.

The target job needs space for the retained inner archive, staged contents, restored cache, official dependency cache, and build outputs. The existing code deletes the outer ZIP before staging, but actual available disk and archive inventory remain an operational prerequisite.

The candidate is a saved Git blob only. Root remains responsible for integrating it after the required operational review and for binding any execution to the exact reviewed source/manifest. No workflow or branch was mutated in this review.
