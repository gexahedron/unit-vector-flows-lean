# Independent V10 evidence and repair review

## Verdict and immutable scope

V10 is **failed incremental feedback**, not acceptance of the identity-face action. All 64 explicitly permitted dependency roots and the complete non-owned import boundary passed. Twelve owned roots passed, ReferenceAdoption failed, and two downstream roots were blocked. The full fresh build, Audit and runtime acceptance verifier did not run. The original blueprint action remains Open.

The tested proof is `8b58ed06c72d5c2501f7f0242c073159b252b9b2`, tree `830a79c91aae950cd1801016cec8f0079854f940`. The compiler helper is `0ba55633c6a0800fc04736e062da31072be6d426`, tree `928e00a988e07257844c3f163a2eb7d4b9b9c2bf`. Actual [run 48499944792](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48499944792), attempt 1, job 148991467608 completed with failure.

The unchanged action scope is 15 implementation origins, 81 public heads, 11 expanded definitions and 16 fresh roots including Audit. The tested inventory SHA256 is `acfc1db1df9897b0731e2a34a39f77727b751c8abe2d1b58b288d86fcb763094`.

## Independent transport, source and receipt checks

I checked the live GitHub run, job and artifact identities, including their producer repository, helper commit, attempt, sizes and digests. I then independently read both complete small ZIPs, recomputed whole-file SHA256s and read every member in full, checking its CRC and size.

| Artifact | Bytes | Whole ZIP SHA256 | Members |
| --- | ---: | --- | ---: |
| Bounded evidence 16381506589 | 4,976,848 | `87710b414750bb621968f2a46b60d078911b050470e7c4f6c1845cb5b793b3e5` | 176 |
| Checkpoint status 16381114580 | 16,698 | `87c028e15931a2cd9bbb1634c4a1f85f205a842f3fbc874f154cc4aa247bd33d` | 3 |

Expanded sizes are 15,452,490 and 104,128 bytes respectively. The two guard bodies are byte-identical, with SHA256 `aaecb5842fdb6fa18c3442b451bea24625609b055eb84c7ce49f3fe0bcdf6d90`.

The guard matches all 80 immutable source Git blobs and SHA256s, the four pinned verification inputs, the exact requested 15 owned roots plus Audit, and the compiler/configuration identity. I independently compared the previously authenticated 80-source map with the four cumulative source repairs and required equality of the entire result with the actual V10 guard. The reviewed source-control SHA256 is `a9117d959bf340949368947a9b55474e6d5fa7c23c64382503d9d8e95d9a5d11`. Inputs remained stable during the run.

The official compiler is Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, binary SHA256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`, under the unchanged common ABI `46bc52e7df9951794fac271d46a5013a`.

I independently reconstructed all 171 guard-required text bodies: probe logs, explicit plans, build and plan logs, and common-controller receipts. All 24 actual common runs have matching source/root/hash plans, summaries, compiler identities and exit codes; their complete incremental logs occur in the outer build logs. Each uses the required warnings-as-errors path, and every common summary records acceptance as none. No strict result, full fresh output, Audit transcript or runtime-verifier result is present.

There are 27 no-build probes: 25 passed, and two owned-root import probes were blocked downstream of ReferenceAdoption. All eleven dependency-stage probes and the complete external-boundary probe passed. The evidence does not claim every owned import probe succeeded.

I independently fetched the final decoded producer job log and checked its exact 123,103-byte body against SHA256 `3ce604df4012a740c18a6d783a699afcf5a19ec5a3d7d49e7ea560babaae7ad7`.

## Actual compiler findings

| Owned roots | Actual result |
| --- | --- |
| MovingAttachment, CertifiedTransfer, IdentityNative, ReferenceGauge, ReferenceReadout, ReferenceRadius, SameTube, CertifiedIdentity, MovingIdentity, ReferenceGeometry, ReferenceMoving, CertifiedMovingIdentity | Successful incremental checks |
| ReferenceAdoption | Failed during construction of the moving-reference record |
| SelectedIdentityAdoption, MovingSelectedAttachment | Blocked at the owned import boundary |

The previously reviewed CertifiedIdentity, CertifiedMovingIdentity and ReferenceGeometry repairs now passed their actual incremental checks. This does not replace the required fresh check or exhaustive Audit.

The complete ReferenceAdoption build log is 9,759 bytes, SHA256 `d7b9c86d9e0450998b5f3ece2b2082176ebec2521b5acf35dc36a542aab30e57`. I read its full body. It reports:

- A dependent compact-tube transport mismatch at line 110 after simplifying the reference-gauge equality.
- A function-application error at line 132: the smoothness theorem already has the asserted smoothness proposition, because its tube parameter is implicit.
- A trace-plane equality goal at line 167 involving the transported reference frame, accompanied by unused-simp-argument warnings.
- Missing norm synthesis for the certified spatial-jet background at line 168.
- A centre-frame equality mismatch at line 177 between the original frame and its transported wrapper.

The log alone does not establish that a new candidate compiles. No higher heartbeat or instance limits were used to reinterpret these errors.

## Independent source-only repair review

The separately frozen candidate for ReferenceAdoption has SHA256 `6e92dc111c7b8ffc9a736f1fc7198c18b7a638c13212aba79c773bcb453098bf` and Git blob `c461bda7207558d1837919b9b311217a66f87f12`. Its patch SHA256 is `3f8f0da090dcc22fee560198c27df85a511911a49d08c97296f96a56fbc2312c`.

I checked the candidate manifest and all of its members, matched the original source byte for byte with immutable proof 8b58ed06, and matched its diagnostic copy with the authenticated complete log. The original source SHA256 is `44515b887db3fa9f899445a1e995d48fb93c7a725ce245b9078b639d5c8a3ec0`, Git blob `0bfde8fc7d116c0c03ca1be8e4e862ad6f41688e`.

The candidate preserves the whole import/options/variable prefix, the explicit definition statement, all four public heads, and the complete text of the three projection theorems. Their `rfl` proofs remain unchanged. It adds no assumption, axiom, new selected datum or resource limit.

The frame wrapper now has literally `Fr.frame` and `Fr.matrix` as its data fields. The compact-tube wrapper has literally the original `T.radius`, `T.tube` and `T.smoothReadout`; only the dependent proof fields use the existing reference-gauge equality. Consequently the raw compact-tube and radius obligations use the already supplied equalities directly, and the centre-frame obligation retains the same original frame. The planes proof explicitly identifies that literal frame, with the existing gauge identity and proof irrelevance accounting for the boundary membership witnesses.

I checked both original structure declarations and the compiled readout theorem. Writing `contDiff_certifiedReferenceFiniteReadout (T := T)` supplies its actual implicit tube parameter. The branch-local spatial-jet `NormedAddCommGroup` is obtained by unfolding the existing abbreviation and inferring the canonical product instance, exactly as in the already compiled ReferenceReadout module. It introduces no arbitrary norm or mathematical premise.

This is a positive **source-only, uncompiled** repair decision. It preserves the original certificate, map, frame, tube, weight and literal selected-section contract. The full required compiler and Audit gates still apply to the eventual immutable source containing this candidate.

## Durable compact evidence packet

I independently verified every payload against the frozen packet manifest: 193 payload files, 738,947 bytes, plus the manifest itself. Its SHA256 is `735d9e9735e789b3375393f24effffd9d363f13002b39ff36c57b166cd7afaf4`. All 175 retained diagnostic members and all three status members are byte-identical to the independently authenticated ZIP bodies. All 171 guard-required proof bodies and the complete final producer log are present and exact.

The sole omitted full member is the 15,199,642-byte donor checkpoint mapping, represented by its precise digest and bounded summary of 102,086 entries. Its original SHA256 is `b6dc4dde3a358b50f16fec6fe9b35fb71f063e9f8f06891168bacd98458d858f`. I checked that its recorded source, producer and compiler identity match the pinned V9 donor. No proof log, common receipt or acceptance record is omitted.

The separately staged one-source repair overlay matches the reviewed candidate exactly. Its inventory changes only ReferenceAdoption's source hash, producing inventory SHA256 `058d8f7d7f1e0f8785ecceb88f618ca8236fa4545e83e3c2358ea14e2644c486`; all public-head and expanded-definition arrays are unchanged. The original author packet is retained byte for byte, the historical checkpoint text is preserved, and no Audit, runtime-verifier, contribution, common-controller or compiler-configuration edit is part of that overlay. This verification is source-only and does not alter the V10 outcome.


## Checkpoint and mathematical boundaries

The authenticated status reports a successfully packed native checkpoint, explicitly labeled cache/progress only. Live artifact 16382561573 has outer size 3,639,093,502 bytes and SHA256 `169e02de19648889a4dd7550144474e4f442a9d52ef15caad6afdc7bcedbe2f6`. The authenticated inner metadata records 3,639,093,144 bytes, SHA256 `25b3beb67216d1ccdce842074c20295f41f277b78864e6e3c988a4cc29686b73`, and 102,107 files. I did not download or admit the large native archive. Any reuse must pass the unchanged authenticated common-restorer checks and exact-source no-build guards.

The source retains the actual selected local packet and its literal joint section, the original positive weight and certified linearization, both starting profiles, all proper stages including the empty stage, and full chord quantifiers. No additional compatibility or target-Fredholm premise is introduced by the reviewed repair. V10 supplies no fresh axiom audit or acceptance of that mathematical contract. The target remains Open until the complete fresh build and independent Audit/contract review succeed; the original parameter-sections prerequisite remains a separate open input.
