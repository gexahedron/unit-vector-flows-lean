# Independent V9 evidence review

## Verdict and exact scope

V9 is **failed incremental feedback**, not acceptance of the identity-face action. The authenticated run has nine successful owned incremental checks, two failed owned roots and four blocked owned roots. All 64 explicitly permitted dependency roots and the complete non-owned import boundary passed. The full fresh build, Audit and runtime acceptance verifier did not run. The original blueprint action remains Open.

The tested proof is `9e6cc3f1308d2f65b5cab1ff145ea2fce3636e9b`, tree `804fb4896c6ac6d9bfd520cfe6b5d175d9332217`. The compiler helper is `c5749c6cb565e6c0c1a39fd72fc51c468b651efb`, tree `3f63f93ced5f57a2bd42850c6038c41bf7da70f1`. Actual [run 48487997383](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48487997383), attempt 1, job 148951588485 completed with failure.

The later published proof `cbc481b33a981efcb8211eae61c99ce6c23ccf57` additionally escapes one ReferenceAdoption record label. V9 did not test that new byte sequence. Its two failed source files are unchanged between the tested source and cbc.

## Independent transport and source checks

I checked the live GitHub artifact IDs, names, sizes, digests and producer identities, then independently read the complete two ZIPs after the executor recovered. Every archive member was read fully, checking ZIP CRC and member sizes; the extracted guards are byte-identical.

| Artifact | Bytes | Whole ZIP SHA256 | Members |
| --- | ---: | --- | ---: |
| Bounded evidence 16375746122 | 4,969,791 | `c2efe6f4ea26cb667b7aa4641f679bb67842beb0697094bc7357d892f8fd5d07` | 164 |
| Checkpoint status 16375572837 | 16,437 | `ace9d824b27093683719434a0c824fed0d309c7072916c90a8409a0453110184` | 3 |

Expanded sizes are 15,449,767 and 101,487 bytes respectively. The matching guard SHA256 is `c6ba2fd1fb196ed36fa170d0d70f0522c728f1f59661279782a2a8b718a6c3bf`.

The guard matches all 80 immutable source Git blobs and SHA256s, the four pinned verification inputs, the compiler identity and configuration, and the exact 15 owned roots plus Audit. For source SHA256s, I independently compared the authenticated prior 80-source binding with the three reviewed V9 source changes; the entire resulting map equals the V9 guard. The helper source-control SHA256 is `97f47b99219f0493994df2ba119cffce1c20bcdfc79a42d3c82051bda9628d8e`. The tested inventory SHA256 is `fcecace514245f86dfc8d686f75a61537aca0f4a3b0531d1382578070f644ad4`.

The compiler is official Lean 4.36.0 at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, binary SHA256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`, under the unchanged common ABI `46bc52e7df9951794fac271d46a5013a`.

I independently reconstructed and verified all 159 guard-required text bodies: probe logs, explicit plans, build logs, plan logs and common-controller receipts. All 22 actual common runs have exact root/source-hash plans, matching summary identities and exit codes, preserved incremental logs, and acceptance set to none. All use the warnings-as-errors build path. No strict results, fresh outputs, Audit transcript or runtime-verifier output is present.

There are 27 no-build probes. Twenty-three passed; the other four are the owned-root import probes blocked by the two failed owned roots. All eleven dependency-stage probes and the final complete external-boundary probe passed. This distinction matters: the evidence does not say every owned import probe succeeded.

## Actual compiler findings

| Owned roots | Result |
| --- | --- |
| MovingAttachment, CertifiedTransfer, IdentityNative, ReferenceGauge, ReferenceReadout, ReferenceRadius, SameTube, MovingIdentity, ReferenceMoving | Successful incremental checks |
| CertifiedIdentity | Four command-parser errors plus one readout equality mismatch |
| ReferenceGeometry | Two unused-section-instance warnings, promoted to failure by the required build policy |
| CertifiedMovingIdentity, ReferenceAdoption, SelectedIdentityAdoption, MovingSelectedAttachment | Blocked at their owned import boundary |

The complete CertifiedIdentity log is 3,676 bytes, SHA256 `59f3aa7d6b99c62b8b27828727efcc057d0fb198a779a40229e96154282d3754`. It reports four unexpected `omit` errors where a theorem documentation comment precedes the scoped omission. This confirms the separate pinned-parser source diagnosis. The remaining error is at line 159: after simplification, hId does not elaborate as the expected equality, although Lean prints visually identical E-valued sides. I do not claim to have identified the complete hidden elaboration difference from that display alone.

The complete ReferenceGeometry log is 4,213 bytes, SHA256 `120e4ec1b2fee091577a0d4d020ff4c8fbc384680c60256ee3337c19614b5ba1`. It reports only unused instances for certifiedReference_ends and certifiedReference_sides: the two finite-dimensional boundary-model instances, two Boundaryless instances and two boundary IsManifold instances. The prior named-label syntax errors are absent. Warnings are still failures under the common build policy.

The independently reviewed next candidates address exactly these findings: relocate six existing scoped omissions before their documentation comments across CertifiedIdentity/CertifiedMovingIdentity; replace CertifiedIdentity's final simplifier transport by ordinary congruence of the entire weighted E-valued readout using the existing shrink_frame and hResidual equalities; and omit exactly the six warned instances in each of the two ReferenceGeometry theorems. These are **uncompiled repairs**. Their review does not change the interpretation of this V9 run or its action status.

## Durable compact evidence packet

I independently verified every payload file against the frozen packet manifest: 181 files, 704,725 bytes. The manifest SHA256 is `4f007f6d253c67279957c6ab2e77b87504906d77904c6726491fced3610a64b3`. All 163 retained diagnostic text bodies and all three status bodies are byte-identical to the independently authenticated ZIP members. Metadata, producer output, source controls and coverage records are included.

The sole omitted full member is the 15,198,450-byte donor checkpoint mapping, retained through its exact hash and bounded summary; it is not a missing proof log or acceptance record. Its SHA256 is `b632dc347480ecce6f69c3825aa21a2f01c6dfa1a940d44bab8cace27e8d1f57`. Every required proof body is retained in full.

A separate read-only reader at commit `e361e861d9d3ef1dbf3fe5c927b14a1b5c46c801` was prepared while the executor was offline. I independently reviewed its exact three blobs and actual run/job binding. This review uses the subsequently recovered original ZIPs directly; it does not depend on completion of that separate reader.

## Cache and mathematical boundaries

The authenticated status reports a successfully packed native checkpoint. Live artifact 16376380162 has outer size 3,637,418,638 bytes and SHA256 `10b580d82bd38187be5546edb519a135998e0397e26a85d0051436299a918c27`; the authenticated inner metadata records 3,637,418,280 bytes and SHA256 `34d928b0f5330c40e556864582f0fa4b98911b9547ef1b33abc4d853e4cde280`. I did not download or admit that large native archive. Any reuse remains subject to the unchanged authenticated common-restorer checks and exact-source no-build guards.

The source contract remains 15 implementation origins, 81 public heads, 11 expanded definitions and 16 fresh roots including Audit. The source retains the actual selected local packet and its literal joint section, the original weight and certified linearization, both starting profiles, all proper stages including the empty stage, and complete chord quantifiers. V9 provides no fresh axiom audit or mathematical acceptance for that contract. The target remains Open until the required complete build and independent Audit/contract review succeed; the original parameter-sections prerequisite remains a separate open input.
