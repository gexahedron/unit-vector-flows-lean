# Independent review of the local scoped evidence verifier

Date: 2026-12-09  
Reviewer: paper_review, independent of author cache_validation.  
Reviewed control commit: `80e0a7915623e024c2aa328287079968145a452b`.

## Verdict and scope

No source-level blocking defect found. The local verifier is suitable for independently reviewing the scoped producer's original small artifact with authenticated connector records, independently obtained source snapshots and a separately reviewed current specification.

This review establishes the control logic and its stated trust boundary. It does not assert a successful producer packet. The included first-run specification identifies failed diagnostic run `48320518023/1` and must remain diagnostic evidence. The corrected producer specification at `e898c49860badb755010f427a892fc81edbf2a65` is also reviewed below; no successful packet is asserted.

## Exact controls and retained acceptance logic

The reviewed file `tools/lean/continuation_finite_energy_receive_scoped_4210.py` has Git blob `14a2f9b79a894944863f58574d648f427f93ac29` and independently recomputed SHA256:

`f4676a9f94a130f27e01475ce3cd4bf315f008f14737ad35f5f8aa3781258561`.

The readme has Git blob `67dd806738d47ad374e9a2e4ebbb3335a1f29413` and SHA256 `e8ccb265b3bcc369cf1dc2c4a997b62e3cdcf97a6ecacddbf26246a2fb159249`.

I independently compared the entire `inspect_audit` function with the previously reviewed original receiver at `6dce5598d795e60d6b53ec1b1f1c1d301cf83f4a`. Its complete function text is identical.

The strict-results logic retains exact root and audit inventories, source/compiler hashes, successful zero exits, stable inputs, warning-as-error/single-thread/10000 MiB flags, fresh output destinations, all six owned artifact facets, raw log hashes and earlier-fresh-owner import consistency. The envelope adaptation locates the current run under `run/`, reads inventory digests from the scoped manifest, and additionally binds the actual integration base.

The 24 public names/kinds/owners, six origins, three complete contract bodies, complete declaration counts and recursive Std3 axiom policy remain specification-driven and fully checked. No audit or fresh-root gate has been weakened.

## Explicit provider trust boundary

The verifier makes no network request and uses no credentials. It consumes fixed-name records obtained through authenticated GitHub connector reads. Its documentation and output correctly state that unsigned local JSON cannot authenticate itself.

The caller must supply unmodified original run-attempt, job-attempt, artifact, commit/tree and full original job-log responses for the exact current producer. The verifier retains those records and hashes them in the output.

It checks the successful exact run/attempt, reviewed PR head, repository and workflow path; the single successful scoped-check job and required successful steps; the exact artifact name for the run/attempt; artifact/run/head association; provider ZIP digest and byte count. The genuine provider endpoint provenance remains the caller's responsibility, as explicitly documented.

## Small archive integrity

The ZIP must contain exactly `evidence.tar.gz`, `evidence.sha256` and `manifest.json`. The verifier rejects extra, duplicate, linked, nonregular, directory or encrypted entries and bounds their sizes. The provider digest authenticates the ZIP, and its checksum authenticates the inner tar.

The first tar member must be the bounded manifest, byte-identical to the outer manifest. The complete file inventory must match all actual members. Every member is a regular file with a canonical relative POSIX name, no parent traversal or backslash, and a unique name. Every body is hashed and checked against its declared size and SHA256.

The source/control inventory is exact. The strict inventory is exactly seven roots times six facets. Remaining permitted namespaces are raw run JSON, raw logs and the optional donor receipt. The total inventory and extracted sizes are bounded. Extraction uses exclusive creation under new task-owned directories.

The verifier executes no artifact code, compiler, shell or cache restoration and writes no repository ref.

## Actual checked source, workflow and base

The scoped manifest must preserve the real source commit, GitHub run/attempt/event/SHA, PR head, PR number and branch. The actual checked commit must have ordered parents `[CHECKED_BASE_SHA, reviewed producer head]`.

The reviewed producer head/tree and original proof-reference head/tree are independently bound to supplied commit responses. The event base must match the original run's PR record. When it differs from the actual checked base, an untruncated comparison response must demonstrate that it is an ancestor and end at that checked base. The required complete comparison can fail closed if an eventual base delta is too large for the supplied response.

The original planning log and the source-checker's printed source/base/proof-reference/ABI receipt must agree with the manifest. The plan's base and comparison base must equal the actual checked integration base.

All sixteen exported source/control files must match the reviewed SHA256 specification, independent snapshots and regular Git blobs in the actual checked commit's complete tree. The executed workflow is additionally bound to its own recorded workflow commit/tree. Compiler executable/version, Lake version, platform, architecture, ABI and configuration hashes are checked.

The helper's original-proof ancestry check remains part of the independently pinned successful producer control. The local verifier also preserves the original reference identity and the exact corrected producer identity.

## Cache provenance and fresh evidence

A cold run must retain the successful authenticated donor decision, original donor receipt and common-restorer log text. The supplied original main donor API records must match pinned `48169698680/1`, source `8dff0128950400292d98f16e584be93e058ac31e`, artifact `16223281123`, size and ZIP digest. Receipt producer/source/compiler identity and separate donor state must match.

A subsequent run may instead demonstrate its compatible task-owned cache key, original cache-restoration log and skipped donor step. The two provenance routes are distinguished explicitly. The verifier does not claim to redownload the full donor.

Borrowed dependency body availability remains an informational report. The accepted common-Lake model and recorded stable inherited namespace are preserved. Every owned fresh artifact and raw transcript is independently rehashed from the small packet.

## Corrected current producer specification

The immutable corrected producer head is `e3d6b4242f984a948a67c85029b2e7c9205da555`, tree `202ef68a292014da6a865933ad9a0cd3f3846549`; I verified that commit/tree pair through GitHub.

The reviewed current specification for run `48322839627/1` includes the separately reviewed corrected source hashes:

| File | Current SHA256 |
| --- | --- |
| `FramedEnergy.lean` | `334778ff209113dd6d306f4b5a15df666db894a7d616b75f2aa04494e978a4e2` |
| `PreglueLp.lean` | `76e8fc9b30d574361fb1e4ed0c919831bc0f296b4493ac48fda8ea07ec7edf6e` |
| `continuation_finite_energy_evidence_4210.py` | `e4c64d01f28034bb8eebb9af2e0e1f379e8a21fead82603c05283401c27cbdd4` |
| Activated scoped workflow | `495f705a292596ac96228977745b593c63961497bfc7822881ec3fd38092b125` |

I read the current helper/workflow at that immutable head. Relative to the previously reviewed exporter, the helper changes only the two source hashes and an explanatory comment; the workflow bytes are unchanged. The other five Lean hashes and common-control hashes remain those already independently reviewed and must be retained in the current specification.

I independently reviewed `scoped-receiver-spec-e3d6b424.json` at commit `e898c49860badb755010f427a892fc81edbf2a65`, Git blob `3f45ed5355dd3e4ff2496372882591da14e02c21`, SHA256 `72d0b84d383e99e3afe8bddf177479289a90f70b29980c1d12d68ddaee56d1c7`. All sixteen pinned source/control hashes and all seven module hashes agree with independently reviewed bytes. The original proof reference, compiler/ABI, root inventories and all 24 required name/kind/owner rows are unchanged. The new run/head/tree/workflow identities agree with the intended corrected producer.

The exact run-attempt API independently confirmed run `48322839627/1`, head `e3d6b4242f984a948a67c85029b2e7c9205da555`, and the custom workflow path. Its status was still `in_progress` during this review. The specification is suitable for the eventual packet at those identities; this approval does not mark the producer successful.

The accompanying `source-snapshot-e3d6b424.json` report has SHA256 `a347862ceb0c7a1ca66ff28d27f3b0343c40cb217b422c433f1ed75f07d7255e` and records all sixteen pinned files. The eventual verifier must still bind the actual checked merge's independently fetched snapshots and Git tree.

## Verification boundary

The supplied local-check report identifies this exact verifier SHA256 and records nine syntax/synthetic-envelope checks. I read the report and did not repeat optional tests. It explicitly states that no actual successful producer packet was reviewed.

After a successful run, use its separately reviewed specification and original authenticated provider/snapshot inputs. The verifier's successful receipt then supports the evidence portion of acceptance. The separate mathematical review of the actual complete public types and contract bodies against the paper remains required.

No proof or control source was edited and no workflow was launched during this review.
