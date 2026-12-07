# Hosted integration fallback — inactive source-review draft

This directory contains a transport driver and **inactive** workflow templates. It is not a compiler result, an action acceptance, or a request to merge a helper branch. No ready pin, executable workflow, acceptance payload, or pull request is included.

The source review branch is based on immutable preparer commit
`e1a5dc895b7bbaf2a5e5610f0db6e136f82e4b05`. The driver fetches that exact published
`review/coherent-broken-collar-integration/prepare_integration.py` and requires SHA-256
`ad16e7993a9a0459815fcab037dd6a18481c1798b553256e40d44417d8ba9fe2`.
It never rewrites the preparer or substitutes another implementation of its gates.

## What must exist before activation

1. A **successful actual independent-checker run** and its accepted reports artifact, with independently recorded repository/run/attempt/job/head/PR/workflow identities, artifact ID/name/digest/size, raw upload-job log hash, raw acceptance hash, raw inventory hash and checker input-pin hash. The current historical failed checker pin is unsuitable. No successful report is assumed by this draft.
2. An existing immutable **source-integration base commit**, with exactly one parent: the separately pinned latest main. Its only changes must be additions absent from main: missing files from the exact 52-source contribution manifest and the four published contribution documents, all byte-identical to the accepted proof tree. It must not replace peer sources, coordination, metadata, evidence or geometry. Both jobs fetch this same existing Git object; they do not independently reconstruct a commit with unstable timestamps.
3. Independent source review of this driver, the exact workflow being activated and its actual pin. The templates remain in `review/` as `.yml.txt` until that review is complete. There is intentionally no `preview-pin.json` or `stage-pin.json` here.

The first activation would install the preview template as
`.github/workflows/coherent-broken-collar-hosted-preview.yml` on a separate
`codex/coherent-broken-collar-hosted-preview-6f8b` branch. A later independently reviewed activation would install the stage template as
`.github/workflows/coherent-broken-collar-hosted-stage.yml` on
`codex/coherent-broken-collar-hosted-stage-6f8b`.
Those activation branches and triggering PRs are not created by this draft.

## Separate authentication chains

The checker report artifact is named
`coherent-broken-collar-independent-review-<CHECKER_RUN_ID>-<ATTEMPT>`.
The reviewed checker at `1ca0486c891ae46134c8999584a684b320232705` writes exactly:

- `acceptance-result.json`
- `authenticated-project-closure.json`
- `provider-records.json`
- `provider-job.log`
- `checkpoint-provider-job.log`

The transport authenticates the checker run, successful job, reviewed workflow source, fixed PR/head, successful upload step and exact artifact provider metadata. It hashes the raw job log and requires its upload ID/name/digest to agree with the artifact. It downloads the ZIP through a no-redirect authenticated GitHub API request, follows only a validated HTTPS redirect using a **new request without Authorization**, checks the exact ZIP digest/size, and rejects unexpected, duplicate, nonregular, encrypted or oversized members.

The identifiers inside `acceptance-result.json` belong to the **proof producer**, not to the checker artifact. In particular, its `workflow_commit` is the producer's synthetic merge commit. The driver never treats it as the checker workflow commit. It separately checks the producer run/job/artifact metadata against the accepted report and binds the report to the checker source, actual checker input pin, raw source inventory and both producer/checkpoint logs. Full raw files remain in the output.

## Read-only preview

The preview job has `contents: read` and `actions: read`, with checkout credentials not persisted. It performs no remote Git write.

It checks out the pinned source base and latest main, verifies the additions-only base transaction, and runs unchanged ad16 `preview`. It prints and exports the **complete mathematically relevant preview**:

- Original and proposed broken-collar action records, including the full statement, assumptions, files, evidence and conditional premises.
- Original and proposed source-audit contracts, including all original/new source checks.
- Every one of the 24 direct inputs, with its complete statement, assumptions, witnesses, status and action digest.
- The complete unfinished-input list, proposed aggregate counts, original audit counts, scope boundary and all proposal/acceptance/source-manifest/inventory identities.
- A readable before/after diff of the action and source contract.

Large `baselineTracked`, `baselineUntrackedSha256`, `originalSourceHashes` and `originalReviewFiles` maps stay intact in the full raw `proposal.json`; their counts and canonical hashes are printed separately. They are never removed from the actual proposal.

The successful preview artifact has exactly 14 files (declared by `PREVIEW_FILES`), including the full proposal, mathematical preview, readable diff, original node, raw pin, unchanged preparer log, all five accepted checker reports and transport provider/log records. `preview-report.json` records the SHA-256 of every other file. The separate action review must bind the SHA-256 of the **entire raw proposal**, not merely the shortened display.

## Separately accepted stage

Stage additionally requires the real successful preview artifact and an **independently authored action-review JSON**, fetched from a fixed repository commit/path/hash. It does not generate that review or fill in acceptance decisions.

The unchanged preparer recomputes the full proposal byte for byte and validates the independent action review before writing its seven staged files. The driver:

1. Applies exactly those seven hash-checked files in the isolated source-base checkout.
2. Runs exactly `python3 blueprint/build.py`.
3. Allows only the seven staged paths plus the two generated HTML/SVG paths in the candidate diff.
4. Creates a local candidate commit and runs unchanged ad16 `verify-final` against that exact commit and transaction.
5. Checks that main still equals the reviewed pin.
6. Creates only a fresh branch named
   `codex/coherent-broken-collar-candidate-6f8b-<proof12>-<actual-run-id>-<actual-attempt>`.

The branch name is derived by code, not supplied by a pin. Publication first checks absence and then uses an **atomic empty expected-head lease**:
`--force-with-lease=refs/heads/<candidate>:`.
An existing branch is rejected and is never updated. No code path updates main or PR #41, creates a pull request, or merges anything. The user/root must inspect the published candidate and independently decide any later PR or merge.

GitHub's `contents: write` job permission is repository-wide; GitHub workflow permissions do not support per-branch token scopes. The draft therefore confines its sole write operation with the fixed branch constructor, explicit allowlist, empty lease, bounded source tree and completed verifier. This write-capable source and activation pin require independent review before launch. The token is not persisted in checkout configuration, passed in command-line arguments, or forwarded to redirected downloads; ordinary subprocesses receive a sanitized environment.

## Freshness and failure behavior

A changed main head causes rejection; there is no silent main refresh or rebase after review. Create a new base, preview and action review. The head check cannot lock main atomically with creation of a different branch, so the final candidate remains rooted at the recorded main pin and still requires a current-main review before any later merge.

The driver preserves raw proposal/transaction/acceptance bytes and hashes, provider records, full verification logs, the exact staged files and candidate identities in downloadable artifacts. Failure diagnostics use a distinct name and do not count as a successful preview or candidate artifact. No compiler, retry, memory, linter, axiom, graph or mathematical acceptance rule is weakened.

**Validation status of this draft:** prepared while the local executor was offline. The source has not been run, parsed by Python, or exercised against a successful checker artifact. The inactive workflow includes a Python syntax check before any future invocation. This source review and later real evidence remain required.
