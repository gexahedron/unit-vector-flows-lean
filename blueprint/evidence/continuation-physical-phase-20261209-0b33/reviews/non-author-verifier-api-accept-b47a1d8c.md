# Independent review of the artifact API Accept correction and recovery identity

Date: 2026-12-10 UTC. Reviewer: `/root/final_contract_review`, non-author of both candidates.

## Verdict

**Bounded source GO** for verifier candidate `b47a1d8cb6bc4cdcdc21f2cdc3c4e8c068751fa8` and **strict recovery-identity GO** for helper candidate `9e0114c0ddecfe2271df375efb2392c2ad8a1742`.

The observed failure is now localized to the artifact-download request with HTTP 415. The verifier change makes exactly that request use GitHub's documented API Accept value. It preserves the raw-byte response reader, cross-host credential stripping and all verification conditions. This is an evidence-grounded request correction, not a claim that a corrected hosted run has already succeeded.

The new recovery helper accepts exactly the corrected verifier source hash. It preserves the previous helpers unchanged and adds no permissive fallback. Its existing 38 data-only synthetic checks passed independently against the actual corrected source bytes. No actual archive stream was recovered.

No workflow was activated, no active ref moved, and no proof, gate or primary/integration source changed by this reviewer. I ran no Python verifier or Lean compiler and executed no archive content.

## Actual diagnostic failure, independently bound

| Field | Exact value |
|---|---|
| Verifier run / attempt | `48447210449` / `1` |
| Job | `148813899270` |
| Actual source | `42d6c3836d3af6eff58a44a74b93136ebd9caa89` |
| Actual branch | `codex/continuation-phase-artifact-verify-0b33` |
| Actual job | `verify-original-artifact` |
| Result | completed / failure |
| Attempt-specific API interval | `2026-12-10T01:26:12Z` to `2026-12-10T01:26:18Z` |
| Complete log UTF-8 bytes | `13391`, including leading BOM |
| Complete log SHA256 | `6f1e89d1e1ddde6980feee40cb5a183455d597a4e5f117c52a95cc8c0e91d425` |

I fetched the complete actual log and attempt-specific jobs response independently. Checkout and explicit checkout/pin checks succeeded. The sole verifier protocol result is a failure whose diagnostic fields are:

```json
{
  "exception_class": "HTTPError",
  "http_status": 415,
  "stage": "artifact_download"
}
```

It appears inside `PHASE_ARTIFACT_VERIFICATION_FAILED` at 01:26:16 UTC. No successful integrity report, stream or final completion marker follows. The stage is selected by the reviewed fixed-label diagnostic handler for the artifact ZIP API request. It identifies the request stage without exposing a signed URL or response body.

The first generic failure did not establish this cause; this later actual diagnostic is the concrete basis for the one-line correction.

## Official API contract

I independently opened the official [GitHub REST Actions artifacts documentation, Download an artifact](https://docs.github.com/en/rest/actions/artifacts#download-an-artifact) on 2026-12-10.

For `GET /repos/{owner}/{repo}/actions/artifacts/{artifact_id}/{archive_format}`, the documentation recommends `Accept: application/vnd.github+json`, describes a redirect to the archive download, lists HTTP 302, and requires ZIP as the archive format. Its example follows the redirect while sending that API Accept header.

This supports changing the API request header even though the eventual response body is downloaded as ZIP bytes. It does not require parsing the ZIP as JSON. A successful live download after this correction remains to be observed.

## Exact verifier delta

| Object | Exact pin |
|---|---|
| Candidate commit | `b47a1d8cb6bc4cdcdc21f2cdc3c4e8c068751fa8` |
| Candidate tree | `36a3302ea27633321cfc9a8c82c53b32bb313083` |
| Sole parent | `42d6c3836d3af6eff58a44a74b93136ebd9caa89` |
| Only changed path | `tools/lean/continuation_phase_artifact_verify_0b33.py` |
| Previous script blob | `4dd6085f634c63d15e429ca73cfe4e5cc41a3137` |
| Previous UTF-8 bytes / SHA256 | `50908` / `83f2c9a162509202ca30656660eba7f742db5be385fbcea2939532adeb518c5e` |
| Corrected script blob | `8d22ad034c0f99789514e15379c2a9ff4327108c` |
| Corrected UTF-8 bytes / SHA256 | `50866` / `03fcc6f934aaf931242e3b2fe392b6f54418ffc31e370485f8bf55877de9e559` |

The actual commit contains one modified file and exactly one added/one deleted line:

```diff
- "Accept": "application/octet-stream" if binary else "application/vnd.github+json",
+ "Accept": "application/vnd.github+json",
```

I fetched both complete source blobs, independently recomputed their UTF-8 sizes and hashes, counted each changed literal once, and checked both exact forward and reverse replacement. All other bytes match.

The download function still calls the request with `binary=True`, receives the same response object, reads raw one-MiB byte chunks, hashes and writes those bytes, enforces the exact pinned size during transfer, and requires the pinned final size and SHA256. The helper's separate metadata `get` method remains the only route here that parses its response as JSON. Changing Accept does not select that method.

The fixed API origin/path, Authorization token, API-version header, User-Agent, request timeout, sanitized diagnostics, HTTPS redirect restrictions and removal of Authorization/Cookie/Proxy-Authorization on cross-host redirects are unchanged. All archive bounds, source/Git bindings, producer pins, source-graph reconstruction, receipt/output checks, complete audit checks and acceptance flags are byte-identical. Workflow and pins are unchanged because the entire commit modifies only this script line.

### Explicit Python-test limitation

The author reported that a proposed two-case Python mock was attempted but the executor returned HTTP 502 before process creation. It did **not** execute and has no passing result. I did not rerun it or treat static review as a runtime test. The source comparison and official API documentation support this bounded GO; the next actual hosted verification must establish operational success.

## Exact matching recovery helper

| Object | Exact pin |
|---|---|
| Recovery candidate commit | `9e0114c0ddecfe2271df375efb2392c2ad8a1742` |
| Recovery candidate tree | `14b224180c01518a09f900d90ca910ff41423863` |
| Sole parent | `8fe106738570b34f211f27e0a5cd1ad8dd2b488b` |
| Only added path | `blueprint/evidence/continuation-physical-phase-20261209-0b33/artifact-verification/recover_verifier_log_api_accept_0b33.js` |
| New helper blob | `87c509f705f377b519e55cc81ac464851843ddf5` |
| UTF-8 bytes / SHA256 | `33601` / `975c57c053acb23a0608ad630f689ecc0e35e17fd81a91b1513f953fb273e9c7` |

I fetched the candidate commit, complete new helper and both older helpers at that candidate. The commit adds exactly the named file, 562 lines and no deletions. The original helper remains blob `ec4cfe26294993cb5e7b1081d2f423882b09b92d`; the preceding diagnostic helper remains blob `cf7d627f1c1e8e70a25535b1232a674025008037`.

The new file is the complete original `ec4cfe26` helper with exactly its single unique `VERIFIER_SHA256` literal changed from:

```text
dd99344196adeabf827094f6520b4be2738eed1f38f2c75ed36dfa569ada1eba
```

to the independently rehashed corrected script:

```text
03fcc6f934aaf931242e3b2fe392b6f54418ffc31e370485f8bf55877de9e559
```

The old literal occurs only in the original, the new literal only in the new copy, and each occurs once. Complete forward and reverse substitution both match exactly. No parser, stream inventory, identity comparison, completeness check, acceptance check or returned limitation changes.

### Independently executed synthetic checks

After verifying that exact source delta, I executed only the reviewed data-only helper's existing `selfTest` in the functions V8 environment, passing the complete actual corrected Python source as data. All 38 existing checks passed. They include known SHA256/Base64 vectors, strict Unicode handling, the exact new verifier-source hash, ten-stream multi-chunk recovery, timestamped log recovery, and rejection of malformed, incomplete, duplicated, reordered, wrongly hashed, wrongly identified or acceptance-changing fixtures.

The actual returned boundaries were:

```json
{
  "tests": 38,
  "reviewedVerifierSha256": "03fcc6f934aaf931242e3b2fe392b6f54418ffc31e370485f8bf55877de9e559",
  "syntheticFixtureOnly": true,
  "actualProducerTranscriptRecovered": false,
  "mathematicalReview": "pending",
  "fullActionAcceptance": false
}
```

These synthetic checks do not supply an original artifact or producer transcript. The new helper must still receive the exact independently established actual verifier identity, original producer pins and complete real log. Older helpers must continue rejecting this new script identity.

## Acceptance and publication boundary

The original successful producer remains run `48425272066`, attempt `1`, job `148737072694`, source `e781f88e356706c1aa09a6e30b2601e0ef811de2`. No producer pin is changed.

This report supplies no original ZIP/tar rehash, complete fresh-receipt/output/input acceptance, actual recovered strict transcript, mathematical acceptance promotion, phase status transition, peer prerequisite acceptance or archive publication. Those remain dependent on a successful corrected verifier and independent review of its complete actual output. The source-only Conditional eligibility discussion does not bypass that boundary.

## Immutable links

- [Observed diagnostic job](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48447210449/job/148813899270)
- [Exact verifier correction](https://github.com/gexahedron/unit-vector-flows-lean/commit/b47a1d8cb6bc4cdcdc21f2cdc3c4e8c068751fa8)
- [Exact matching recovery helper](https://github.com/gexahedron/unit-vector-flows-lean/blob/9e0114c0ddecfe2271df375efb2392c2ad8a1742/blueprint/evidence/continuation-physical-phase-20261209-0b33/artifact-verification/recover_verifier_log_api_accept_0b33.js)
