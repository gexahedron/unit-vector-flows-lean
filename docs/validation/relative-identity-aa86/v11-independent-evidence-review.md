# Independent V11 evidence review

## Verdict and exact scope

V11 is **failed incremental feedback**, not acceptance of the identity-face action. All 64 explicitly permitted dependency roots and the complete non-owned import boundary passed. Twelve owned roots passed; ReferenceAdoption failed and its two downstream consumers were blocked. The full fresh build, Audit and runtime acceptance verifier did not run. The original action remains Open.

The tested proof is `a14704f62ecdfda050ceb353c2e7cb522b1807fe`, tree `3330058653b7dea52f063d4bcc876a38044eccc0`. Its helper is `a3ecbd7f68e1eba60a8191106835eb4cce33920a`, tree `27ee7965cbaf1126acd69326d486015ee4240957`. Actual [run 48507908824](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48507908824), attempt 1, job 149018399842 completed with failure.

The scope remains 15 implementation origins, 81 public heads, 11 expanded definitions and 16 fresh roots including Audit. The tested inventory SHA256 is `058d8f7d7f1e0f8785ecceb88f618ca8236fa4545e83e3c2358ea14e2644c486`.

## Independent archive, source and receipt verification

I independently checked live run, job and artifact identities against the reviewed helper, expected push event, branch, workflow, attempt and repository. I then read both complete small ZIPs, recomputed their SHA256s and read every member fully, checking CRCs and sizes. Their guards are byte-identical.

| Artifact | Bytes | Whole ZIP SHA256 | Members |
| --- | ---: | --- | ---: |
| Bounded evidence 16384024881 | 4,977,199 | `13c26a9740d40cf2234d7764dc253ae2f84c98beb321635cc49daa9de5ad050e` | 176 |
| Checkpoint status 16386675080 | 16,685 | `0fa3a69b78002041e013c3d254555e3a6978d4dfc783a67ac455273516f647e1` | 3 |

The expanded sizes are 15,451,904 and 104,138 bytes respectively. The matching guard SHA256 is `7bcb7e8436424c6f29f60154f0761965c19881888f98ade9c57352ffa4b924aa`. The diagnostic archive was first available during native packing; its evidence is now bound to the completed failed run.

The guard matches all 80 exact source Git blobs and content SHA256s, all four pinned verification inputs, the requested fifteen owned roots plus Audit, and the compiler/configuration identity. I compared it with the independently reviewed immutable a14704f6 input map, whose 90 source/configuration/verification/contribution blobs and all 80 direct import lists had been checked before launch. The helper control SHA256 is `e10d8a7ce12fc2b2b7e56c3b7ab8622e7bab77204f79e7c03158f9746a19a831`. The guard confirms stable inputs.

I independently reconstructed all **171 required text bodies**, including probe logs, explicit plans, build logs, plan logs and common-controller receipts. All **24 common runs** have matching source/root/hash plans, compiler identities, summaries and exit codes; their complete incremental logs occur in their outer build logs. Every build uses warnings as errors, and each common summary records acceptance as none.

There are 27 no-build probes: 25 passed, while two owned import probes were blocked downstream of ReferenceAdoption. All eleven dependency-stage probes and the complete external-boundary probe passed. No strict results, full fresh outputs, Audit transcript or runtime-verifier output is present.

The official compiler remains Lean 4.36.0 at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, binary SHA256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`, common ABI `46bc52e7df9951794fac271d46a5013a`.

I independently fetched the final decoded producer job log: 123,114 bytes, SHA256 `d3befea3ecb9ae17703b69a8e2dce1b93602d53c3974b3d4b923cc09177a453b`. It matches the retained packet body.

## Actual owned results and failure body

| Owned roots | Actual result |
| --- | --- |
| MovingAttachment, CertifiedTransfer, IdentityNative, ReferenceGauge, ReferenceReadout, ReferenceRadius, SameTube, CertifiedIdentity, MovingIdentity, ReferenceGeometry, ReferenceMoving, CertifiedMovingIdentity | Successful incremental checks |
| ReferenceAdoption | Failed during the retained reference constructor |
| SelectedIdentityAdoption, MovingSelectedAttachment | Blocked at the owned import boundary |

The complete failed build log is 8,195 bytes, SHA256 `a129d84991610aec3a59912091379f834a297e6244f1092af8051dfd28a773ba`. I read and independently authenticated the full log. The tested ReferenceAdoption bytes have SHA256 `6e92dc111c7b8ffc9a736f1fc7198c18b7a638c13212aba79c773bcb453098bf`, Git blob `c461bda7207558d1837919b9b311217a66f87f12`.

The concrete diagnostics are:

- Line 105: simplification of `Fr.matrix_eq q v` leaves the derivative evaluated at the original map, while the target is evaluated at the identity-gauged map.
- Line 198: the trace-plane simplifier makes no progress; Lean reports that the expression involving the original frame at the gauged centre is not type-correct under implicit transparency.
- Line 199: the canonical norm branch's `letI` triggers the style warning recommending `let` inside a proposition. Warnings are fatal under the unchanged common build policy.
- Line 204: the original certified physical first-jet bound does not elaborate as the expected bound after simplification.
- Line 211: the centre-frame proof retains the original frame, while the expected expression names the local reference-frame wrapper.
- The constructor consequently has an unsolved goal. The diagnostic's printed elaboration placeholders are not admitted source declarations.

These are the actual reported failures. The earlier explicit-tube-parameter application error and missing norm-instance diagnostic are absent from this log, but the whole module still fails. No compiler acceptance of ReferenceAdoption is inferred from the changed error set.

The next repair is being developed separately against these concrete diagnostics. Any source-only review of it must remain distinct from this failed run; this review does not assert that an uncompiled repair succeeds or alter the original hypotheses.

## Exact compact evidence packet

I independently checked every payload against the frozen manifest: **194 files total**, comprising 193 payload files of 733,367 bytes plus the manifest. The manifest SHA256 is `f0d04d7b0c5510a44b66ec98498a8a7d0fbbaf797cd0bfdb94eb06ce4e45ade9`.

All **175 retained diagnostic members**, all three status members, all 171 required proof bodies and the complete final job log are byte-identical to the independently authenticated originals. The metadata and exact source/control bindings are retained.

The only omitted full member is the donor checkpoint mapping: 15,202,786 bytes, SHA256 `b46b77a4b63d2f6d58bc4069b70ad9f16f8d635ec75bcf58d4498dc6add7f5db`. Its bounded summary preserves the original header, exact digest/size and 102,107-entry count. No required proof log, common receipt or acceptance record is omitted.

## Native progress and acceptance boundary

The authenticated status records successful packing of native progress, explicitly without proof acceptance. The live native artifact is **16386625122**, outer size **3,638,976,409 bytes**, SHA256 `ee39d3fb4cc79037e154d9eef61513fdaa6e28b3e18a89a45a0f9e81301f469d`. Authenticated inner metadata records **3,638,976,051 bytes**, SHA256 `e03ea792ac50583269a568170bec24f5d6c6139601bc6fa8bb617d62d9fec8c8`, and **102,107 files**, produced from a14704f6. I did not download or admit that large native archive.

Future reuse remains subject to complete outer/inner, membership, marker, compiler and source checks through the unchanged common restorer and exact-source no-build guards. Cached progress does not accept a later source revision.

The full required 15-origin/81-head/11-body/16-root contract and all existing gates remain unchanged. V11 supplies no fresh exhaustive axiom/type/body Audit or mathematical acceptance. The original identity-face action stays Open until the complete fresh, actual Audit, runtime and independent contract/evidence gates pass; its original parameter-sections input remains separately Open.
