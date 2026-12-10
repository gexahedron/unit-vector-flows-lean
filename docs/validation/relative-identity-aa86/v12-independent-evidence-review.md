# Independent V12 compiler-evidence review

## Verdict

This is authenticated incremental compiler feedback for proof commit `2c4efc30e1ae9765bc23910c353b79ac030068a8`. It is not acceptance of `continuation-analysis--identity-face-regularity`.

All 64 explicitly permitted dependency targets and the complete non-owned import boundary passed. Of the 15 implementation roots, 13 passed the unchanged common warnings-as-errors incremental checks, `SelectedIdentityAdoption` failed, and `NativeRelativeContinuationSectionMovingSelectedAttachment` was blocked by that import failure. The full fresh build, exhaustive Audit, and runtime evidence verifier did not run. The action remains Open.

The previous `ReferenceAdoption` failure is resolved at this tested source: its actual incremental result passed. The remaining failure is in the next selected-packet construction module. A successful restore, completed diagnostic-upload step, or successfully packed native checkpoint does not establish proof acceptance.

## Immutable producer and source binding

| Item | Exact identity |
|---|---|
| Repository | `gexahedron/unit-vector-flows-lean`, repository and head-repository ID `1477884363` |
| Proof commit | `2c4efc30e1ae9765bc23910c353b79ac030068a8` |
| Proof tree | `f35874ba5324d0b60a6000e2797a6c787545d8d6` |
| Proof parent | `a14704f62ecdfda050ceb353c2e7cb522b1807fe` |
| Helper commit | `598cf3b8d506dd5650deeb7a915e4310aa7c6e15` |
| Helper tree | `9e40c8ad71c4e3107d8b95282bb27c61b6ddd7d2` |
| Helper parent | `a3ecbd7f68e1eba60a8191106835eb4cce33920a` |
| Workflow run | `48512621902`, attempt `1`, push event, run number `12` |
| Job | `149034467693`, `bounded-check` |
| Final run and job conclusion | `failure` |
| Workflow | `.github/workflows/identity-cache-export-aa863.yml` |
| Producer control blob | `ec7ae2713b2044a6dc890999c4ef3231ac2db59d` |
| Producer control SHA256 | `c4133903cb941767e0b4c96694db56c7029ca486c82395c683921003fc6872b0` |
| Unchanged checker blob | `28c3a5d0ee4562b3cd00ae04ad32ca72da9c5de9` |
| Unchanged checker SHA256 | `001fc76f8a9d9eed8a68fc5a0b422235398d3324d0b5cbb2ad46e5ec6b140dde` |
| Inventory SHA256 | `bceffe4e0e624b0e48775028a7d333a77993fffcb7a58d66f27e6a31de80c988` |

I independently re-read the live GitHub run, job, and all three artifact records. Their repository, attempt, helper commit, branch, and workflow bindings match the reviewed producer. I also re-fetched and rehashed the immutable producer control and workflow, and checked the proof commit/tree/parent.

The preserved independent pre-launch review checked all 90 source/configuration/verifier/contribution inputs and all 80 direct-import records at this exact proof tree. For this evidence review, the actual guard's 80 Git-blob identities and 80 SHA256 values match that independently retained binding exactly. All four verifier-input records, five configuration hashes, compiler identity, requested roots, and requested Audit match the control; the guard records stable inputs.

The scope is unchanged: 64 dependency targets, 80 guarded source records, 15 implementation origins, 81 required public heads, 11 expanded definitions, and 16 intended fresh roots including Audit. Counts describe the declared review scope, not declarations accepted by an Audit that has not run.

## Complete small-archive authentication

| Artifact | Bytes | SHA256 |
|---|---:|---|
| Diagnostic ZIP `16390450305` | 4,979,333 | `78d05bfa69b4d8d31b11b260bf7d437e268c00e0fec684623e355a8e0be95d50` |
| Status ZIP `16391096227` | 16,819 | `0548b977928759a78295a946e3833a35214f85ec526e79a3101b3193ecd09e46` |

Both original ZIPs were read completely. Their byte lengths and SHA256 digests match the live GitHub artifact metadata. Every member was decompressed and CRC-checked; per-member SHA256 and extracted text bytes were checked. Duplicate names, absolute paths, traversal components, backslash paths, and symlink entries were rejected.

The diagnostic ZIP has 182 members, totaling 15,453,686 expanded bytes. The status ZIP has three members, totaling 105,404 expanded bytes. Their two copies of the guard are byte-identical:

`4db383e5722e700f66cbc689ba2fa95339b1c5edb41b56f23a762080155694a3`.

The diagnostic donor map was also fully read from the authenticated ZIP: 15,202,786 bytes, SHA256 `4dcb37d2b607ca731d7653b22f7312402cef9dd9f45212f925424d49bd5b3209`. Omitting that large map from a compact text packet does not mean that the original ZIP or the map was skipped during authentication.

The complete decoded producer-job log was independently fetched through GitHub and matched the recovered file: 126,393 bytes, SHA256 `8401c7a9926af1dadcecb72f7a1380fb93be695bf8017a68108c0ae7cffcc421`.

## Guard and common-receipt coverage

The independent check resolved all 177 guard-required probe, plan, build-log, and common receipt bodies. Each guard-listed digest matches its complete body. It checked 25 common build runs: the 11 permitted dependency stages and 14 attempted owned roots.

For every attempted common run, the separate plan equals the plan embedded in its summary. Source commit, exact root list, per-root source hashes, compiler/configuration identity, process exit code, and common status agree with the outer guard. Each summary says acceptance is `none`. Each complete common incremental log occurs in the corresponding outer build log. The actual commands use `--wfail`; they do not use `--fresh`.

The 27 import probes comprise 26 successful probes and the final consumer's blocked probe. All 11 stage boundaries and the complete non-owned boundary passed. No outside dependency was silently promoted into a cold build target.

The actual owned results are:

| Result | Count | Scope |
|---|---:|---|
| Passed incremental check | 13 | Includes the repaired `ReferenceAdoption` |
| Failed incremental check | 1 | `SelectedIdentityAdoption` |
| Blocked import boundary | 1 | `NativeRelativeContinuationSectionMovingSelectedAttachment` |
| Full fresh build | 0 | Guard explicitly records not run |
| Audit and runtime verification | 0 | No strict/Audit/runtime-verifier outputs exist |

The guard acceptance string remains `incremental-feedback-only-full-action-unchecked`.

## Exact remaining compiler feedback

I read the entire authenticated failure log, not only its status or a selected excerpt:

`proof-evidence/logs/owned-14-SelectedIdentityAdoption-build.log`

It is 6,779 bytes, SHA256 `5f8cb7b245503a7130baa160de76de9579039218902877f633a501b4806c1ac8`.

The compiler reports:

- At line 251, the finite-energy proof retains a continuation density where the target requires the ordinary strip density. The pointwise identity has not transported the whole integrand in the produced proof.
- At line 225, the kernel reports metavariables in the resulting `zeroNeckOrdinaryStrip` declaration.
- At line 256, the kernel rejects the certificate-frame application: the supplied frame is indexed by `v.map`, while the function expects `u₀.map`. This occurs after the preceding strip declaration has failed; the log does not establish that it is an independent mathematical defect.
- At lines 366 and 379, the two original-profile existential transports fail. The printed sides conceal distinctions beneath embedding wrappers that were not unfolded. Both original selections must be transported coherently rather than replaced.

These are the concrete inputs for a subsequent source repair. This review neither claims a repaired candidate compiles nor proposes a new mathematical premise. The original map, complete chords, original selection S, its radii/limits/member selectors, original weight, both profiles, and literal selected joint-section packet must remain unchanged.

## Native checkpoint provenance and limits

The final status archive authenticates successful packing by the unchanged common writer, despite the compiler job's final failure.

| Item | Exact value |
|---|---|
| Native artifact | `16390391379` |
| Outer ZIP bytes | 3,639,884,870 |
| Outer ZIP SHA256 in live artifact metadata | `498d64161cbb5002e73b412586329ccffba133044dbb6e929c183220b3b4437d` |
| Inner checkpoint bytes | 3,639,884,512 |
| Inner checkpoint SHA256 in authenticated status | `a42a09e2e4270d9faee3b6703ab58729d77329414c3bbe9f300dff5b9b78ef74` |
| Reported checkpoint file count | 102,115 |
| Checkpoint source | `2c4efc30e1ae9765bc23910c353b79ac030068a8` |

The native archive itself was not downloaded, decompressed, restored, or independently byte-authenticated locally. The outer digest is live artifact metadata; the inner digest and count are authenticated producer status. A later receiver must still perform the established complete archive, marker, compiler, source, ABI, and unchanged-restorer checks before admission.

The local environment temporarily went offline before direct recovery resumed. The prepared read-only reader rebind was never published or launched. A local review-JSON save initially encountered insufficient disk space. The verification was rerun without filesystem writes and completed successfully; a single subsequent small-file save also succeeded. This did not change either archive, the guard, source files, helper files, or acceptance gates.

## Acceptance boundary

No source, helper, compiler controller, cache, or blueprint status was changed by this review. The original action stays Open until all 15 implementation roots and Audit pass the required fresh run, the runtime evidence verifier succeeds at the actual paths, and the actual complete audit/type/body/recursive-axiom and original same-packet contract reviews pass.

This document records V12 evidence at the immutable source above. It does not transfer compiler success to any later repaired commit.
