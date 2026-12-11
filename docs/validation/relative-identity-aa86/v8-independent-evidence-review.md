# Independent review of authenticated v8 compiler evidence

## Verdict and immutable scope

This run supplies **nine successful incremental implementation checks, two failed implementation checks, and four blocked implementation checks**. All 64 explicitly allowed dependency targets and the complete non-owned import boundary passed. **The full fresh build and the exhaustive Audit did not run. There is no proof acceptance, and the original identity-face action remains Open.**

The reviewed source is `2e643d5d167c11de370b4cca5cc3dbfd63384245`, tree `4379d2128a86abe11b2f855bdede29701340349a`. The verification helper is `a40ff3b9acaebe232d382e1533e3ddc200f11928`, tree `13de1f0c9071022bf6d3652ddd8de7a42840bb28`. The actual GitHub run is [48483109978, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48483109978), job `148935308769`.

The requested contribution remains 15 implementation origins, 81 public heads, 11 expanded definitions, and 16 full-fresh roots including Audit. Those are requested source-inventory counts; this failed incremental run did not produce an accepted exhaustive transcript establishing them.

This review was performed independently of the helper author and the evidence receiver. It made no compiler invocation, native-cache restoration, source change, helper change, blueprint change, or status promotion.

## Artifact and run authentication

I independently fetched the live run-attempt, jobs, and artifact metadata through the authenticated GitHub connector. The run/attempt/job, push event, workflow path, helper commit/tree, branch, repository ID, and head-repository ID match the previously reviewed immutable helper. The live job ultimately concluded failure at the explicit failure-exposure step, after successful preservation of the diagnostic and native-progress artifacts.

| Artifact | ID | Exact bytes | SHA256 |
| --- | --- | ---: | --- |
| Bounded compiler evidence | 16373075226 | 4,960,356 | `faaaec014001122569f7dc9f45fcfb69362a3cc8c6fdbf7bb67b7edc55615c6f` |
| Checkpoint status | 16373070856 | 16,446 | `26a5df9c33b6a0a338fee111ab487c7367001fe2d4e292a7cf4d8eef23a12d59` |

I hashed both complete small ZIP files against those live artifact digests. I checked every member's ZIP CRC, path safety, uniqueness, and absence of symlink entries, and compared every extracted file byte-for-byte with its corresponding ZIP member. The diagnostic archive has 164 members with 15,412,566 logical bytes; the status archive has three members with 101,496 logical bytes.

The two archives contain identical guard bytes, SHA256:

`287580e6b8eca97256c6cd43a87a1614460b176ada4c9fbd68ba28c732147f54`.

This is full authentication of the complete small archives, rather than a selective extraction or an unverified large-download claim.

## Source, controller, and command binding

I independently checked all 80 guard source records against the final approved helper control, the previously authenticated immutable proof-tree bindings, and the actual retained source bytes. Every Git blob and SHA256 matches. The direct import lists agree with the reviewed control.

The checked control is blob `924640afa7e7dbb520f8afe8c18db2c6c690f9b8`, SHA256 `be393804c04a0f6902586e39bce7f3d38c6b053722107a784d898e7f5b657bf9`. Its contribution and requested roots/audits match the guard. The unchanged contribution is blob `06ba44ff062aabec7db22563447712e26e6e7fc7`.

I also checked the five compiler-configuration/controller hashes and all four exact verifier-input blobs and SHA256s. In particular:

- Inventory: `7f48c18024c7e947dd47035126850570e83ea7ba3e7c0a8bf2a00a2a841b88bc`.
- Identity evidence verifier: `e0a13982bfaa840445fb3827168d15bdeb8f6a3c305b903f2afbec82a3b04f9e`.
- Common Lean gate: `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e`.
- Shared audit parser: `7118184050d7eeb38a0180cc3b22f3b8855e6b8549a15f5acf57c4fc599af304`.

The recorded compiler is Lean 4.36.0 at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, compiler SHA256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`. Its configuration agrees with the source and the established native ABI `46bc52e7df9951794fac271d46a5013a`.

For all 22 actual builds, I checked the guard-bound build-log SHA256 and plan SHA256, exact source commit, per-root source hashes, requested roots, absence of an Audit or whole-project request, and the archived common-controller plan and summary. The summaries match the guard's exit codes and compiler identity and explicitly record no acceptance. All build logs use the unchanged common `lake --no-ansi --wfail build` route.

For all 27 import probes, I checked the guard-bound log SHA256 and exact `lake --no-ansi --wfail --no-build build` arguments. I independently reconstructed each stage's complete outside direct-import set, each owned root's direct imports, and the final complete non-owned boundary. These agree with the probe scopes. Thus 71 guard-bound logs/plans/probes and 22 common-controller summaries were checked.

## Actual dependency and implementation results

All eleven dependency stages passed, with stage sizes:

`5, 16, 8, 1, 1, 1, 1, 1, 1, 9, 20`.

These are the unchanged 64 explicit targets. The newly allowed twenty-parent stage passed its complete outside-import guard and its common build. The complete non-owned import boundary also passed, including the previously missing selected-all-strip ancestry. This is native guarded cache/build evidence for the recorded source, not an inference from artifact filenames.

| Result | Implementation modules |
| --- | --- |
| Passed incrementally | MovingAttachment; CertifiedTransfer; IdentityNative; ReferenceGauge; ReferenceReadout; ReferenceRadius; SameTube; MovingIdentity; ReferenceMoving |
| Failed | CertifiedIdentity; ReferenceGeometry |
| Blocked by owned import failures | CertifiedMovingIdentity; ReferenceAdoption; SelectedIdentityAdoption; MovingSelectedAttachment |

The four blocked modules were not counted as passes. Their guards blocked compilation because required owned modules had failed; no failed import was silently promoted into a cold dependency build.

The full-fresh gate correctly remained closed because all fifteen incremental implementations had not passed. The guard records `full_fresh.status = not-run`, `inputs_stable = true`, and acceptance `incremental-feedback-only-full-action-unchecked`. There is no fresh Audit transcript or accepted original-action receipt from this run.

## Concrete compiler findings

### CertifiedIdentity

The authenticated log has SHA256:

`fedf5b0bbee16297ecf383ed36053bf6f637c6c0a5c4b7e402842931f0f72780`.

It reports six unused boundary instances on `identitySlice_fderiv_eq_certifiedLinearization`: the two boundary finite-dimensional instances, two Boundaryless instances, and two boundary IsManifold instances. It also reports that simplification retained the restricted tube's map under `continuationNativeResidual`, although the frame comparison had succeeded. The source already has a public equality of the entire compactified maps via `SpatialStripTube.shrink_map`; the failed simplification is not evidence of a new mathematical assumption.

A separate uncompiled repair candidate scopes the exact omissions and applies the existing map equality through an explicitly model-space-valued residual. Removing these unused arguments from the first theorem has a directly traceable unused-variable consequence for its derived wrappers. Such later candidate changes are not tested by this immutable run.

### ReferenceGeometry

The authenticated log has SHA256:

`383ed3dd197cfde90f95bc86f4b1ca026ca4d602139e5863f9fdbe39e4adfadb`.

It reports two parser errors at the explicit named-argument labels `(planes := planes)`. The local notation reserves `planes`, so its use as a named binder needs the escaped identifier `«planes»`. I independently checked the separate candidate: it escapes exactly eleven such labels, adds 44 UTF-8 bytes, and inverse replacement recovers the original source byte-for-byte. No explicit theorem statement meaning, proof operation, hypothesis, import, resource limit, weight or selected witness changes. That candidate also remains uncompiled in this run.

The earlier v7 realization-wrapper timeouts no longer occur in the retained route: the trimmed CertifiedTransfer module passed its actual incremental check in about 10.6 seconds. This does not upgrade the removed research wrappers or the whole action.

## Preserved native progress

The authenticated small status archive records successful packing by the unchanged common checkpoint writer at the exact proof source. The live native artifact is:

- Artifact `16373070850`, outer size 3,636,607,534 bytes.
- Advertised outer SHA256 `1bc9e03179de4d00fa9bc11cca52327281652d8180f482ce25eea62751fb8c80`.
- Authenticated pack receipt's inner size 3,636,607,176 bytes.
- Authenticated pack receipt's inner SHA256 `f97ffe5712c7cf2e05cdf3c480975408fb07a61dfb4411a99f60e32a3d3a4441`.

I did not download or locally hash that large native archive, and did not admit it into a cache. Future reuse must authenticate its outer and inner bytes, source/producer/compiler identity and all per-file mappings through the unchanged common restorer. Its usefulness is dependency and incremental progress; it is not proof acceptance.

## Remaining gate

The original identity-face action stays Open. Its source candidate still carries the actual selected local packet and the original five prerequisite arrows; this evidence review introduces no additional mathematical premise. A repaired immutable revision must pass the common fresh build for the fifteen implementation roots and Audit, the complete recursive axiom/type/definition checks, and independent original-contract review before any Conditional publication is considered.
