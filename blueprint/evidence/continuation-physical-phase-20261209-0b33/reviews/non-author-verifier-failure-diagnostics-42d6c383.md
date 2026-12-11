# Non-author review of the first artifact-verifier failure and bounded diagnostics

Date: 2026-12-10 UTC. Reviewer: `/root/final_contract_review`, non-author of the verifier and proposed diagnostic change.

## Verdict and scope

**Source/privacy GO** for the exact diagnostic-only candidate `42d6c3836d3af6eff58a44a74b93136ebd9caa89`. The candidate adds bounded failure context without changing a request, credential, redirect rule, integrity check, producer pin, workflow, successful return, or acceptance boundary. It is not a demonstrated correction of the underlying network/API failure. No successful archive verification is claimed.

This review used read-only GitHub requests and the previously reviewed data-only UTF-8/SHA256 codec. I did not execute the Python verifier, a compiler, archive code, network mocks, cache tools, or a workflow, and changed no source or active ref.

## Independently observed failed attempt

| Field | Value |
|---|---|
| Repository | `gexahedron/unit-vector-flows-lean` |
| Verifier source | `352097b3d78fafa2325ce5b944ad74ac41690410` |
| Verifier run / attempt | `48431908276` / `1` |
| Verifier job | `148760460191` |
| Job name | `verify-original-artifact` |
| Guarded branch | `codex/continuation-phase-artifact-verify-0b33` |
| Actual job conclusion | `failure` |
| Attempt-specific API interval | `2026-12-10T00:10:32Z` to `2026-12-10T00:10:45Z` |
| Complete decoded job-log UTF-8 bytes | `13332`, including its leading BOM |
| Complete log SHA256 | `eb58a27c28a543e3956c01ce7a4edf5b2022de16f35a975dc44edb11d8a09509` |

I fetched the complete job log independently and recomputed its UTF-8 size and SHA256. I also fetched the attempt-specific jobs response, which identifies exactly the expected source, run, attempt, job and branch.

The checkout and explicit checkout/pin checks succeeded. The actual verification step failed approximately 1.5 seconds after invocation. Its only verifier protocol record was:

```json
{"error":"GitHub request failed; no URL or credentials are logged"}
```

That record was emitted as `PHASE_ARTIFACT_VERIFICATION_FAILED`. There was no integrity report, recovered stream or final completion marker. The full log does not identify a failing endpoint, HTTP status, redirect, or transport exception.

The reviewed source performs producer run, job and artifact requests, then the producer Git commit read, before downloading and checking the original ZIP. Further source requests also use the same wrapper. The short duration and generic wrapper text do not prove which request failed, nor do they establish a malformed URL, permission failure, rate limit, expired artifact or transient server fault. No such cause is asserted here.

The original successful producer remains a distinct identity: run `48425272066`, attempt `1`, job `148737072694`, source `e781f88e356706c1aa09a6e30b2601e0ef811de2`, tree `b7c1c42932ac4e74bf2cb0451f228f891ff875f5`. Repeating the verifier job at unchanged source/pins does not repeat or change the producer attempt.

## Exact candidate binding

| Object | Pin |
|---|---|
| Candidate commit | `42d6c3836d3af6eff58a44a74b93136ebd9caa89` |
| Candidate tree | `4d91abc6276269c627532bb16ce92aee2601a3f4` |
| Sole parent | `352097b3d78fafa2325ce5b944ad74ac41690410` |
| Only modified path | `tools/lean/continuation_phase_artifact_verify_0b33.py` |
| Old script blob | `42b27a3d0c31becea369afaa6bc6ecf82f6dc08d` |
| Old script UTF-8 bytes / SHA256 | `50036` / `dd99344196adeabf827094f6520b4be2738eed1f38f2c75ed36dfa569ada1eba` |
| New script blob | `4dd6085f634c63d15e429ca73cfe4e5cc41a3137` |
| New script UTF-8 bytes / SHA256 | `50908` / `83f2c9a162509202ca30656660eba7f742db5be385fbcea2939532adeb518c5e` |

The actual Git commit and comparison identify one commit and one modified file, with 17 added and three deleted lines. I fetched both complete scripts. The prefix before and suffix after the exception handler are identical. Replacing the new 17-line handler with the old three-line handler reproduces the entire old file byte-for-byte.

The handler still catches only the existing `urllib.error.URLError` / `OSError` classes and raises `VerificationError` without a chained traceback. It maps the already supplied route to one of eight fixed labels: producer run, producer job, producer artifact metadata, artifact download, source commit, source tree, source comparison, or other. It emits the exception class name and an HTTP status only when the caught exception is `HTTPError` and the status has exact integer type; otherwise status is null.

Neither route text nor URL is emitted. Exception text, response bodies, headers, tokens, signed redirect addresses and cookies are omitted. The labels are selected from fixed strings; the route is not interpolated into the error. Existing cross-host Authorization/Cookie/Proxy-Authorization removal is outside the changed hunk and unchanged. The top-level handler still emits one failure record and exits nonzero.

No request URL, Accept/API/version header, token scope, request timeout, source graph rule, archive bound, SHA256/Git binding, receipt check, complete transcript inventory, allowed axiom set, output protocol, workflow permission or producer pin changes. There is no fallback, skipped check, retry loop, success-on-error path, archive code execution or cache admission.

## Recovery identity consequence

The success report hashes its actual verifier source. If this candidate is later executed successfully, its `verifier_script_sha256` will therefore be the new `83f2c9a1…18c5e` digest.

The separately reviewed recovery helper at commit `76a16001f82ab1746ca961b9103e2bda0b1e8011`, blob `ec4cfe26294993cb5e7b1081d2f423882b09b92d`, intentionally pins the earlier `dd993441…1eba` verifier. It must reject a success report from this new script under that old identity. Any later recovery-pin adaptation needs an explicit exact-source review. This diagnostic review does not authorize pretending that the new script is the old one or weakening recovery identity checks.

## Acceptance boundary

The three disjoint mathematical reviews of the original complete producer output remain completed and unchanged. The failed verifier supplies no original ZIP/tar rehash, fresh-receipt/output-payload validation, inherited-input validation, independent reconstructed source graph, or complete recovered strict transcript.

A successful future verifier still requires independent review of its actual identity and complete original-artifact output. No original phase action status, primary workflow pass, final landing acceptance, peer prerequisite acceptance, or raw-archive publication is asserted by this report.

## Direct evidence

- [Actual failed job](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48431908276/job/148760460191)
- [Exact diagnostic-only comparison](https://github.com/gexahedron/unit-vector-flows-lean/compare/352097b3d78fafa2325ce5b944ad74ac41690410...42d6c3836d3af6eff58a44a74b93136ebd9caa89)
- [Candidate source](https://github.com/gexahedron/unit-vector-flows-lean/blob/42d6c3836d3af6eff58a44a74b93136ebd9caa89/tools/lean/continuation_phase_artifact_verify_0b33.py)
