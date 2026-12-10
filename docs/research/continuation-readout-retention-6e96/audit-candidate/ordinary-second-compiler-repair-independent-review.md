# Independent review of the second ordinary-splice compiler repair

**Result: PASS for the corrected four-file source/API delta. UNCOMPILED repair; no fresh kernel or audit acceptance is claimed.**

The comparison source is `dde28a00db906c357a8713808c7c3f64e65b216e`. I read all four complete diffs, checked the relevant production declarations, and independently verified each old source against its immutable Git object. The final byte hashes, Git blob identities and complete unified diffs agree with the repair metadata. Imports and option commands are unchanged in all four files.

## Exact reviewed sources

| Repository path | Final SHA256 | Git blob |
| --- | --- | --- |
| `JainFirst/Unconditional/ContinuationPreglueResidual/AmbientFirstJet.lean` | `c9dba617d139058856c4098c5b18495859ee1018754d0db8eb569c3b84479cfb` | `7404dfe9cf7595c233ec83b4bab40fe487e71f0b` |
| `JainFirst/Unconditional/ContinuationPreglueResidual/AmbientOrdinaryDifference.lean` | `269a460507e79d3824b495f7c6957f32de9dea91f5a92dc0b6537cb13cbb826b` | `1992b934b6e700695b179c734e4c41485e953cd7` |
| `JainFirst/Pairwise/NativeContinuationPreglueOrdinarySpliceRecovery.lean` | `a92f1ab9ef417674b7bea1b1c524ac29a83a95825e46226143b61b0c07931b25` | `cf01206e7294120370e5a8636a6a05b2a9d88619` |
| `JainFirst/Pairwise/NativeContinuationPreglueOrdinarySpliceCoefficients.lean` | `885e6c8f4fcf8a6f8af721a683a1d9445bf7ba76cf3fd829a0e4b0b376052311` | `c05b4b10364453785b593c1ceaf23927a819ba38` |

## Original observed failure

The original failed attempt is [run 48581737955, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48581737955/attempts/1), job `149277043312`. Its orchestration commit is `548c8ec57b449604b9b6c548fe37761ffa7bcf8e`; the workflow SHA256 is `acb353886fdb2be2c2f26255f9f85e2cd3f9fa8c612f79ff40b112cdbbd133be`. Its plan and copied source bytes bind the actual proof checkout to `dde28a00db906c357a8713808c7c3f64e65b216e`.

I independently read and hashed the original incremental log: 22,312 bytes, SHA256 `89d56a1706eb1dfc7ee8c05616c006eea68449f7e63e34c313991c0d95c6c765`. The original plan hash is `6db52ce5c11c4dc06955e347e67e58323ac7c5b291243f654d95bb525c7234d0`; summary hash is `a98e8e0dd0ce74abe39d2ebe8d5b5f0c8ec06baaf981676a718c75d05a9d17f1`. The summary records incremental failure with exit 1 after 40.24351239204407 seconds. The complete original job log is 178,413 bytes, SHA256 `d34a8498fbd8a94b1c976e21906fd36f70430af95cbf006c0fdfa8842c4993bd`.

Both previously repaired analytic roots built. The subsequent diagnostics report unused section instances in the two ambient helpers, domain/type elaboration problems and an unfinished physical readback in the recovery owner, followed by unknown identifiers after its multiline variable declaration failed. There are no strict-results or fresh audit records for this attempt. Successful dependency progress does not constitute acceptance of these repaired files.

## Scoped instance omissions

The final AmbientFirstJet source places `omit [IsManifold I ∞ M] [FiniteDimensional ℝ A] in` immediately before the doc comment of `ambientChordError_differentiableAt`. AmbientOrdinaryDifference analogously omits `[I.Boundaryless]` before the doc comment of `ambientChordError_tail_of_endJets`, and omits `[FiniteDimensional ℝ A]` for private `firstJet_sub_le`. These are exactly the instances named by the actual diagnostics.

Deleting the three added omit lines recovers every original byte of these two files. Their proofs are unchanged. The affected public helper statements become stronger because unused automatically included premises are removed; I do not claim textual identity of all elaborated public types. No linter setting is disabled.

The first uncompiled versions placed the two public omit commands after their theorem doc comments. Inspection of the pinned Lean command parser identified that placement as a concrete syntax risk: an ordinary declaration doc comment precedes declaration modifiers, whereas `omit ... in` is its own enclosing command. The final reviewed versions move each public omit before its own doc comment. This was a source-level parser correction, not a reproduced hosted compiler diagnostic. The former hashes `8edbf63a56749b4c8c18aa71f5da4ba214c0ebd4c33e875007718b7c25c1911b` and `b2b71664fb246b0e36edb81fe6df6b1d27564ee05e2d5bbc5ba8cb54693eb47e` are superseded and are not covered by this PASS.

## Recovery and coefficient interfaces

The explicit `Floer.openStrip` and `Floer.closedStrip` names select the original strip domains. In particular, the enclosing Pairwise namespace also contains a `closedStrip` definition with product-set presentation. Its mathematical agreement with the Floer domain does not make the failed definitional elaboration valid. The repair names the intended existing domain without adding a new domain hypothesis.

The qualified `Floer.StripData`, `Floer.Strip`, `Floer.ContinuationData` and `Floer.ContinuationStrip` references and explicit `I := Iₛ`, `M := Pt`, `form := σ` arguments match the real production API parameters. The original strip data, stage, endpoint chords and solution are now explicitly bound at the recovery-coordinate definition and regional-recovery theorem, and at the corresponding three coefficient interfaces. These annotations preserve the intended original objects and wrapper argument order. They neither select a replacement chart nor introduce a different weight, radius or recovered state.

The recovery readback now uses the existing `C.tube.compactTube_pullback` at the same translated point and the same literal Q coordinate, rewrites `C.compactTube_eq`, and concludes by `hPull.symm.trans hRec.2`. The direction is correct: the pullback equation identifies the canonical compact tube with the actual tube, and the original recovery certificate identifies that compact-tube value with the represented physical point. This uses the same C and Q and assumes no desired physical-map equality.

The coefficient owner was not reached by the failed compiler attempt. Its matching domain/model/binder changes are a bounded source-level propagation of the same demonstrated ambiguity, not additional observed diagnostics. Its previously repaired analytic proof bodies remain unchanged. No coefficient estimate, end-jet premise, quantifier order over necks, or physical identification premise is weakened.

## Acceptance boundary

This review covers the four exact source hashes above and the original failure evidence. The other contribution sources, audit, manifest, compiler controls and budgets are outside this repair and remain unchanged. The reviewed source still requires the normal fresh seven-root build, exhaustive actual-origin audit, and review of the resulting full public contracts before acceptance. The continuation sliced-inverse action remains Open. I ran no Lean or Lake process and changed no production source, cache, controller, or CI workflow.
