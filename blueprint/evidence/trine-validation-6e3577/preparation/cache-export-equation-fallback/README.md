# Portable dependency progress for the trine contributions

This is an unpublished, independently reviewable exporter. It grants no proof
acceptance. The original source-pinned fresh checks, exhaustive axiom audits,
expanded contract checks, authenticated artifact review, and final integration
checks remain separate requirements.

## Why an export is needed

The two-proof helper is PR #96, so its Actions cache is scoped to
`refs/pull/96/merge`. GitHub documents that caches produced for a pull request
cannot be restored by a different pull request or its base branch:

https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching#restrictions-for-accessing-a-cache

The root agent's authenticated cache UI inspection found seven current caches,
all scoped to pull requests, using 9.38 GB of the 10 GB cache quota. No current
main cache was present at that observation. API inspection of the current main
workflow found an ABI-prefix Actions cache restore, but no automatic portable
checkpoint fetch. A successful old main run had no roots and skipped compilation
and cache saving. Another main build was still running. These observations do
not promise that main's cache will remain absent; they establish the immediate
need for a portable fallback without another cold project build.

## Frozen fallback candidate

Publication path: `.github/workflows/trine-cache-export-6e3577.yml`.

Reviewed candidate copy: `trine-cache-export-equation-6e3577.yml`.

Candidate SHA256:
`8e4aa7f43333895af8ab524eeb6bf4091a532efaf3e3c0b6d6f7959e04ba45f5`.

The inline Python is exactly `export_control.py`, SHA256
`ceef9711ba3ee9837f26279e3cd0467c744fec7543b06bb9889b983ed51a8cc9`.
It is embedded in the workflow so the exporter can check out an unchanged,
immutable proof source without adding executable files to that source.

The current fixed producer is equation source
`e0c3591d69ed3b004d06b60526d035153b4f7655`, original helper run `47903016041`,
attempt `1`, successful equation job `146920592195`. It uses exactly:

```
lean-v1-46bc52e7df9951794fac271d46a5013a-e0c3591d69ed3b004d06b60526d035153b4f7655-47903016041-1
```

The known source artifact is `16107101846`, with authenticated ZIP SHA256
`60777d0dc86b43152459c857f9cd73e7b52215af8244e666cea69ea6efb62708`.
Actual original executed workflow commit, Git blob, and SHA256 are pinned
separately from source and head/event commits.

The preferred final producer is the selection source
`49007d9d917813ecb02bab076f95806765472c1f` after its successful job and exact
cache save. Independent static analysis established that all 1,319 inherited
equation project modules are included in selection's 3,637 inherited project
modules, with identical shared source bytes. Its 920 external import boundaries
are included in selection's 1,136, and all three compiler/package configuration
files match. The full comparison is in the root/selection_review handoff, at
`/tmp/trine-static-cache-closure-6e3577/comparison.json`, SHA256
`fd028af2e70da16a880ff7d927a43bc769f8d72c50989846aa51175d8327673c`.
This is static dependency containment, not evidence that every cache entry is
present. Lake must still validate and restore the actual compiled artifacts.

Selection's source/job/name/artifact/digest/cache-key substitution must receive
an exact final review before publication. No trust input is derived from the
artifact being reviewed.

## Required publication sequence

Do not update PR #96 while third run `47909630684` is pending. GitHub evaluates
pull-request path filters over the complete PR diff; a head update can launch
another copy of the third workflow and replace its pending run. The exporter
has a separate concurrency group and never cancels another workflow, but that
alone does not prevent the original proof workflow from being retriggered by
the same head update.

The root agent may publish after the original third run is actually running
or completed. If it is still running, the new helper HEAD must disable future
duplicate proof jobs while preserving the original running control identity
and `cancel-in-progress: false`. Publication and sequencing remain root-owned.

## Exporter's checks

The exporter requires the same-repository PR #96 helper head and checks out the
fixed proof source. Before executing common code, it checks the exact source,
all three configuration hashes, and the common driver SHA256
`058834b6314028acea11e6f29a29b2f91796624c0554d73260ab5860d90f5b41`.

It authenticates the fixed original run/attempt, successful job and cache-save
step, original executed workflow bytes, exact identity record in the completed
job log, exact saved cache key, original evidence artifact identity, and a
unique cache record repository-wide with that exact key, in PR #96 scope. This
rejects an equal key on another ref/version that an exact-key restore could
otherwise select. Cache creation must
fall within the original job. The cache's ID, version, ref, key, creation time,
and size must remain unchanged across restoration.

The official `actions/cache/restore@v4` interface provides exact-hit and matched
key outputs and a fail-on-cache-miss input:

https://github.com/actions/cache/blob/v4/restore/action.yml

This workflow provides no prefix restore keys. It requires `cache-hit == true`
and both key outputs equal the exact reviewed key. The current Actions cache
metadata API requires only Actions read permission:

https://docs.github.com/en/rest/actions/cache#list-github-actions-caches-for-a-repository

The complete compiler/platform/configuration identity must equal the observed
producer identity, including the compiler binary hash and ABI. The workflow
neither runs Lake proof compilation nor changes caches or mathematical sources.

Only `.lean-ci/cache/<ABI>` is packed. A run directory is explicitly forbidden;
private fresh outputs and proof receipts are not repackaged as a new proof run.
The common pack implementation checks every cache-file hash before and after
archiving. The exporter verifies the archive checksum, inventory membership,
source/compiler/producer metadata, disk reserve, and stable source/compiler
identity. The resulting archive retains common `cache-and-progress-only`
semantics.

The actual exporter workflow bytes are read at `github.workflow_sha`, verified
against their Git blob, and saved independently of the checked-out source.
Small provenance is limited to 20 files and 2 MiB before its inventory. Upload
requires the bounds-checking finalization step to succeed. It
includes original and new control identities, API producer records, the
completed producer log hash and selected identity/cache-save statement, cache
metadata, compiler identity, common command, archive SHA256 and metadata hash,
and the uploaded portable artifact's ID, URL, and digest.

## Consumption in a later contribution PR

The existing common `fetch` command always requires producer workflow
`.github/workflows/lean-ci.yml`. Its `--allow-pr` option relaxes event/branch
checks, not that workflow path. Do not broaden that producer allowlist for this
temporary exporter.

A later reviewed warm-up job can authenticate the exact exporter run, successful
job, actual control commit/blob/hash, small provenance artifact ID/digest, and
portable artifact ID/digest; download the portable artifact explicitly; and
call the unchanged common restore operation with the separately authenticated
inner archive SHA256:

```
python3 tools/lean/ci.py restore checkpoint.tar.gz --sha256 REVIEWED_INNER_SHA256
```

The archive must come from the specific reviewed producer. Reading a checksum
from an untrusted adjacent file is insufficient provenance. Successful common
restore verifies the compiler/platform/configuration and complete file
inventory, then restores dependency progress only. The contribution's normal
incremental build and fresh owned-root/audit/Check validations must still run at
its final source commit.

The exporter writes two artifacts: a large portable checkpoint retained for 14
days and a small provenance package retained for 30 days. Keep the final run,
attempt, artifact IDs/digests, archive SHA256, source pin, actual control commit,
and independent provenance review in the durable handoff.

## Local verification performed

Nine focused synthetic tests pass, covering the completed producer schema,
wrong/incomplete producer rejection, wrong/failed job and save rejection,
changed source/control log identity, missing/duplicate/prefix save statements,
foreign/ambiguous cache metadata, exact-hit and stable-cache checks, storage
reserve and unexpected run-output guards, a small fake common-pack round trip,
and inline-source/workflow boundaries. YAML parsing and every embedded shell
block's `bash -n` check also pass. These are control tests; no Lean compilation
or real exporter execution was performed locally.

```
python3 -m unittest discover -s reviews/cache_export -p 'test_*.py' -v
```

## Independent control review

The root agent reviewed the complete control. Agent gap_selection independently
approved the logic at workflow SHA256 `8e4aa7f43333895af8ab524eeb6bf4091a532efaf3e3c0b6d6f7959e04ba45f5`
and inline Python SHA256
`ceef9711ba3ee9837f26279e3cd0467c744fec7543b06bb9889b983ed51a8cc9`.
Two concrete findings were fixed before this approval: bounded provenance
upload now requires successful finalization; and exact cache identity must be
unique repository-wide, rather than only in a PR-filtered API response.

The reviewer independently reran all nine tests and exercised the actual frozen
common pack implementation against a temporary fixture: exactly the three
requested ABI cache entries and checkpoint metadata were included, hashes
matched, and another ABI and non-cache file were excluded. Compiler/API
identities in that integration were explicit fixtures; it was not a Lean or
real cache acceptance test. Final selection-profile substitution and its actual
producer/artifact identities still require exact independent review.
