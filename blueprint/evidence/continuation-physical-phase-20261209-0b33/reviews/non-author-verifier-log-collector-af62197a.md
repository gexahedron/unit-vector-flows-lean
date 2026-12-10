# Independent source review: original verifier log collector

Date: 2026-12-10 UTC  
Reviewer: /root/final_contract_review (non-author of the collector, workflow and Lean contribution)  
Disposition: **GO for the exact source candidate below and its bounded data-only operation.** This is not an observed collector execution, a recovered-log review, or final artifact/mathematical acceptance.

## Exact reviewed objects

| Object | Immutable identity |
| --- | --- |
| Collector candidate | af62197ab0d6bc0593e918de6cbc0a644666e3b4 |
| Candidate tree | d85f698f01903ba6a72e8e2578fa97954ae49714 |
| Sole candidate parent / fixed data parent | e217512d9255978ad13acc6f20daae113f12a71a |
| Fixed base tree | bb74c41c20efeb079184eb0b20189adc2921bc45 |
| Python script | tools/lean/continuation_verifier_log_collect_0b33.py |
| Script Git blob | ce9081557baf4f0dc5f7b3189745ac6486e5c4ca |
| Script bytes / SHA256 | 26,796 ASCII bytes / c41c8e49f9f10008d7d05500448df687a3e4b8aa5b1048acbfe40cf1bfe49691 |
| Workflow | .github/workflows/continuation-verifier-log-collect-0b33.yml |
| Workflow Git blob | 93d7e98d3ef6103626c415480e275052b8e6e735 |
| Workflow bytes / SHA256 | 1,733 bytes / 99d7496638657d5e5478806743c38fa1d2276f8fd9a982e34768e8879f87ffa6 |

I fetched and read every line of both remote blobs, independently hashed their exact UTF-8 bytes, and inspected the candidate commit. The commit has exactly the stated sole parent and two added files: 535 script lines and 49 workflow lines, with no deletions or other changes. The base commit independently resolves to the stated base tree. I also read AGENTS.md at the candidate (blob e33ee367a5dbb13ec8ec204b929b24eaa7781808). No Lean, package, paper, shared gate, existing workflow, original verifier, pin file or mathematical-status change is part of this candidate.

The controller branch is `codex/continuation-verifier-log-collector-0b33`. The only permitted output ref is `refs/heads/codex/continuation-verifier-log-data-0b33-48450063674`. The only output prefix is:

`blueprint/evidence/continuation-physical-phase-20261209-0b33/hosted-verifier-log-48450063674-20261210`

The first data-ref read during this review returned 404 because root had not yet created it. Root clarified the staging sequence, then created the inert data ref. My subsequent independent GET returned exactly that full ref, object type commit, and object SHA e217512d9255978ad13acc6f20daae113f12a71a. This resolved a readiness discrepancy; it was not a collector-code change. I did not create or move either ref.

## Original successful identity

The collector targets the successful artifact-verifier job, not the original Lean producer. The fixed identities match my independent official run and attempt-specific jobs reads:

| Field | Exact value |
| --- | --- |
| Repository / numeric ID / node ID | gexahedron/unit-vector-flows-lean / 1477884363 / R_kgDOWBa5yw |
| Verifier run / attempt / job | 48450063674 / 1 / 148823697410 |
| Verifier source | b47a1d8cb6bc4cdcdc21f2cdc3c4e8c068751fa8 |
| Verifier source tree | 36a3302ea27633321cfc9a8c82c53b32bb313083 |
| Verifier workflow ID | 447675897 |
| Verifier workflow path | .github/workflows/continuation-phase-artifact-verify-0b33.yml |
| Verifier branch / event | codex/continuation-phase-artifact-verify-0b33 / push |
| Job name | verify-original-artifact |
| Job start / completion | 2026-12-10T01:53:24Z / 2026-12-10T01:56:42Z |
| Main verification-step start / completion | 2026-12-10T01:53:27Z / 2026-12-10T01:56:40Z |

The attempt-specific response contains exactly one job. That job and the run are completed/success. The exact six numbered step names and all their completed/success results match TARGET_STEPS, including post-checkout step 8 and completion step 9. The script checks the original run, original attempt, original job, workflow and source commit before download; it rechecks the original run and job after download and before publication. It also saves the bounded raw API responses used for those checks.

This source is the already-reviewed one-header correction of the verifier: script blob 8d22ad034c0f99789514e15379c2a9ff4327108c, SHA256 03fcc6f934aaf931242e3b2fe392b6f54418ffc31e370485f8bf55877de9e559. It is distinct from the older verifier sources that failed before emitting a verification report. The collector does not run any version of that verifier.

The underlying Lean producer remains run 48425272066, attempt 1, job 148737072694, source e781f88e356706c1aa09a6e30b2601e0ef811de2. A successful verifier API conclusion is established; its complete output and end markers have not yet been independently recovered in this review.

## Official API contracts

I independently read the current official documentation:

- [Download job logs for a workflow run](https://docs.github.com/en/rest/actions/workflow-jobs#download-job-logs-for-a-workflow-run): the endpoint is GET /repos/{owner}/{repo}/actions/jobs/{job_id}/logs, requires Actions read permission, recommends the GitHub JSON API Accept header, and returns a 302 Location for a short-lived plain-text job-log download.
- [GraphQL Git reference: updateRefs, RefUpdate and UpdateRefsInput](https://docs.github.com/en/graphql/reference/git): updateRefs is atomic; beforeOid requires the current target to match; force controls non-fast-forward updates. The input includes repositoryId and a list of fully qualified ref updates. The collector supplies exactly one update and performs a separate ref readback.
- [Create a Git tree](https://docs.github.com/en/rest/git/trees#create-a-tree): content creates blob contents, while base_tree preserves entries outside the supplied paths. Creating the tree and commit alone does not update a branch. Contents write permission is appropriate for these Git-object writes.

The implementation uses those contracts directly. It does not use a REST force-patch fallback, a broad ref update, or an overwrite after a rejected lease.

## Controller and workflow scope

The workflow is branch-restricted for push and has an explicit repository/ref/event job guard for both push and workflow_dispatch. The fixed data branch cannot satisfy that guard. Concurrency is isolated to this collector and does not cancel an earlier job.

The job requests only contents:write and actions:read, uses the pinned checkout action, checks out the actual GITHUB_SHA with persist-credentials:false, and sparsely selects the collector script and workflow. Before Python starts, it checks the actual checkout HEAD and tracked-file cleanliness. Python runs with -I and accepts no arguments.

The script requires a real GitHub Actions environment, the exact repository and repository ID, expected GitHub service URLs, controller ref, workflow reference, job key, allowed event and first run attempt. It corroborates the live controller run, workflow and single in-progress job through the API; matches the checkout source with that run; requires the source commit to be a direct child of the fixed base; and requires the current controller ref to remain at that source. These are actual identity checks, not a constructed CI environment.

This GO is restricted to the exact reviewed af62197a commit. The code's generic direct-child check is not an approval of another direct child or any later modified controller. The caller must activate the reviewed source, and later evidence review must retain the actual controller run/job/source identities.

The step has a 27-minute limit, a 26-minute TERM timeout with a 20-second kill grace, and a 30-minute job limit. The script has its own 1,500-second budget and 25-second request timeouts. It has no child process, compiler, archive-code execution or dependency-cache admission.

## Download and privacy review

The raw request starts at the single fixed successful job-log endpoint on api.github.com. The initial API Accept is application/vnd.github+json, consistent with the corrected artifact-verifier request practice and the official job-log documentation.

Automatic redirects and environment proxies are disabled. Every redirect is handled manually, bounded to five hops, and validated before a new request is constructed. The code requires credential-free HTTPS, no fragment or control characters, port 443 or the default, and a permitted GitHub Actions/Azure blob hostname. Authorization and the API-version header are attached only to the initial API request. Every redirect request uses a newly constructed header dictionary without Authorization, cookies or proxy credentials. No token, signed Location, response body or exception value is printed.

The downloader requires a successful uncompressed text/plain or application/octet-stream response, rejects ZIP/gzip signatures, enforces a 256 MiB byte bound, and checks Content-Length when provided. It preserves bytes directly; it does not parse, normalize, decode as Unicode, strip a BOM, repair invalid characters or interpret the downloaded log. A host/media/size or transport mismatch fails closed. An unavailable or newly different service response can still require a later bounded compatibility repair; no such runtime success is asserted here.

## Lossless data representation and bounds

The full raw log is split into consecutive 65,536-byte pieces. The last piece may be shorter. Each piece is encoded once with the standard base64 encoder into canonical ASCII without an added newline, and its filename is a deterministic four-digit index. At most 4,096 pieces can fit the raw-byte limit.

The manifest binds each index, byte offset, raw size/SHA256/Git-blob identity, encoded-text size/SHA256/Git-blob identity and relative path. It also binds the complete raw-byte size, SHA256 and Git-blob identity, preserves the BOM-presence observation, and gives an exact no-trimming/no-separators reconstruction procedure. Original and collector identities remain distinct. The API snapshots have their own byte/hash/blob bindings. The data scope explicitly disclaims archive verification and acceptance.

Output names are allowlisted. Every entry is a regular 100644 blob under the one fixed prefix; duplicates, unexpected names and oversized files are rejected. Raw log bytes become ASCII base64 before entering the UTF-8 Git-tree content API. Other data files must survive an exact UTF-8 decode/encode round trip. This prevents an implicit text conversion of the original log.

The script bounds API JSON responses to 8 MiB, individual data files and API POST bodies to 4 MiB, tree batches to 16 files and approximately 3 MiB of entries, and writes to 280 POST requests with at least 1.1 seconds between them. These are refusal bounds; they do not claim that every theoretical maximum-size response will finish within the wall-clock limit.

## Tree preservation and final ref update

Before download, the script verifies the exact base commit/tree, checks that the output prefix is absent from that base, and requires the precreated data ref to equal BASE. It checks the data ref again after download and immediately before commit/ref publication.

All tree batches start from BASE_TREE or the preceding returned tree. Only allowlisted new leaf paths under the absent fixed prefix are supplied; no deletion, symlink, executable, root-tree replacement or existing source/control path is supplied. The eventual data commit uses the finished tree and exactly one parent: BASE. The controller commit is not inserted as a data-commit parent, so these two new control files do not enter the data tree through this operation.

The final GraphQL mutation fixes repositoryId, sends exactly one RefUpdate for DATA_REF, sets beforeOid to BASE, afterOid to the newly returned commit, and force to false. The code rejects GraphQL errors and requires an immediate GET to resolve to the new commit. A concurrent ref move causes refusal; no retry that drops the lease exists.

Git tree/commit objects may exist without a moved ref if a late step fails. A transport interruption around the atomic ref update can leave an outcome requiring a later readback. Neither possibility authorizes rewriting a moved ref or treating partial publication as accepted evidence.

The collector trusts GitHub's successful Git-object responses during its publication step; it does not independently download every just-written blob. Therefore the ensuing review must fetch the manifest and all chunks, verify the encoded and decoded hashes and exact full-byte concatenation, and verify the final data commit/tree/prefix scope. Those checks are not waived by this source GO.

## Verification performed and limits

Performed: complete remote source reading; exact source/workflow SHA256 and byte counts; candidate parent/tree/two-file delta inspection; fixed base-tree and prepared data-ref checks; independent successful verifier metadata and exact step/timing comparison; official API-contract review; bounded static examination of all request, path, output and mutation branches.

Not performed: Python AST or mocked runtime execution, collector execution, another whole-job-log transport attempt, Git-object/ref publication by this reviewer, any Lean/compiler/cache action, real log reconstruction, original archive re-download, or acceptance promotion. The author's attempted AST-only local check failed before process creation; it is not recorded as a syntax or runtime pass. I found no static blocker in the reviewed source.

After collection, the strict recovery helper for the exact corrected verifier identity is the separately reviewed blob 87c509f705f377b519e55cc81ac464851843ddf5 (SHA256 975c57c053acb23a0608ad630f689ecc0e35e17fd81a91b1513f953fb273e9c7). Recovery must validate the real b47 verifier run identity and all ten complete streams/end markers. The recovered fresh audit marker bytes must equal the independently reviewed 1,039,804-byte stream, SHA256 4dc5de943756331eb98f8b761e672a06555dc3b8f0d9e4d902ca6fe325c8f83b; any difference requires renewed mathematical/output review.

The final original-artifact review still must examine the actual verifier report and its 35 fresh receipts, 210 owned output companions, exact inputs/source bindings, 265 public types, 57 bodies, exhaustive origins/Std3 records and 3,191-module source graph. The original verifier rehashes the archive and included payloads and checks saved dependency-input records; it does not re-download omitted dependency binaries or re-run/install the compiler. Collection and later recovery do not enlarge those guarantees.

**Final bounded verdict:** the exact candidate is suitable for root's authorized, isolated collection of the original successful verifier job log to the fixed prepared data branch. No original verifier/Lean rerun, main/primary/peer ref update, peer archive publication, mathematical-status change or final acceptance is authorized or claimed by this review.
