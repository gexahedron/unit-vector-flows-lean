# Independent nine-family source review and local-packet limitation

Reviewer: `paper_gap_review`, separate from the mathematical implementation authors and the family-readback author.

Action: `continuation-maps--breaking-limit-uniqueness` (claim #184, draft PR #186).

Immutable source reviewed: `gexahedron/unit-vector-flows-lean` commit `59e0bf14c8c872203a3bc781060c29c121901cfb`.

Review date: 2026-12-09.

## Verdict and scope

**Source-level GO for the nine-family mathematical readback.** I independently reread the existing family, regularity, chord, support, and geometry definitions through the GitHub connector at the immutable source above. The mappings supplied by the family-readback author agree with those original sources.

This review concerns mathematical source contracts. It grants no successful Lean compilation, recursive axiom-audit acceptance, imported-binary acceptance, or blueprint action closure. The newly generated local `paper-family-readback.md` and its source-hash companion became unavailable before I could read their exact bytes. This document therefore records an independent review of the author's stated mathematical claims against the immutable repository sources, rather than a byte-level approval of those unpublished files.

## Common application

In every row below the family is the literal stored `K.family`, the continuation parameter is the original supplied `c`, and the central datum is `K.family.data c`. No `data_def` rewrite, replacement datum, new parameter selection, new weight, or new subsequence is needed to apply `ContinuationLimitUniqueness.admissibleFamily_native_limit_unique`.

The negative and positive coefficient identities are obtained from that same stored family's `exact_negative c` and `exact_positive c`, on `Iic 0` and `Ici 1`, respectively. The theorem accepts the full original outer Hamiltonian chord paths and the actual source sequence. It proves uniqueness when the original native convergence readings hold; the family fields alone do not prove existence of a convergent subsequence.

The repository convention is negative infinity = output and positive infinity = input. Accordingly, `Am` below is the negative/output datum and `Ap` is the positive/input datum.

## Exact coverage of the nine constructors

Notation: `G0 = G.vertexConstraint`; `S(s) = edgeStage s`; `Y(i) = nativeTraceEndStageBrane hR small edge i`; `Y0(i) = (Y(i)).support`; `Physical(i) = originalHeightData hRef Up hUp a i`; `Final(i) = originalFinalData hRef Up hUp a i`; and `Lf(i) = chordFinalLower (Physical(i)) G0`. A central pair written `(L,U)` means the constant lower and upper tracks with those supports.

| Original constructor | Am: negative/output | Ap: positive/input | Central tracks | Negative endpoint supports | Positive endpoint supports |
| --- | --- | --- | --- | --- | --- |
| `ordinary Pm Pp s K` | `Pm.data s` | `Pp.data s` | `(G0, S(s))` | `(G0, S(s))` | `(G0, S(s))` |
| `compactPhysical i K` | `Physical(i)` | `Physical(i)` | `(G0, Y0(i))` | `(G0, Y0(i))` | `(G0, Y0(i))` |
| `compactFinal i K` | `Final(i)` | `Final(i)` | `(Lf(i), Y0(i))` | `(Lf(i), Y0(i))` | `(Lf(i), Y0(i))` |
| `ordinaryToIncoming P s K` | `P.data s` | `Physical(s,false)` | `(G0, Y0(s,false))` | `(G0, S(s))` | `(G0, Y0(s,false))` |
| `incomingToOrdinary P s K` | `Physical(s,false)` | `P.data s` | `(G0, Y0(s,false))` | `(G0, Y0(s,false))` | `(G0, S(s))` |
| `selectedCompact pm pp i K` | `Q.data pm i` | `Q.data pp i` | `(G0, Y0(i))` | `(G0, Y0(i))` | `(G0, Y0(i))` |
| `ordinaryToSelectedIncoming P s p K` | `P.data s` | `Q.data p (s,false)` | `(G0, Y0(s,false))` | `(G0, S(s))` | `(G0, Y0(s,false))` |
| `selectedIncomingToOrdinary P s p K` | `Q.data p (s,false)` | `P.data s` | `(G0, Y0(s,false))` | `(G0, Y0(s,false))` | `(G0, S(s))` |
| `selectedMoving s he p b forward K` | `A` | `A` | `T(forward), constant U(s)` | `(T(forward)(chordStart), U(s))` | `(T(forward)(chordFinish), U(s))` |

For the moving row, `A = retainedData hQ W p s b`, `WB = NativeCylindricalAdmissible.bufferedWindow W`, `T(forward) = NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward`, and `U(s) = (upperBrane edge hR s).support`.

### Compact families and the final frame

Each of the eight compact constructors stores a family whose `.family` type is exactly `AdmissibleContinuationFamily (cylindricalContinuationBetween Am Ap) Am Ap univ univ`.

The final-frame row retains its own transported lower support `Lf(i)`. `originalFinalData` is defined using `chordFinalFrameData (Physical(i)) (sphereProductForm_isSymplectic (Dart E))`. Replacing `Lf(i)` by `G0` would change the original contract; neither the stated mapping nor the universal uniqueness application makes that replacement.

`nativeTraceEndFamilyChord` uses the range of `nativeTraceEndStageParam` as its upper support. The existing theorem `nativeTraceEndStageBrane_support` proves by `rfl` that this is exactly `Y0(i)`, so the table preserves the original full chord carrier.

### Mixed incoming support presentations

The original mixed regularity predicates keep the ordinary endpoint as `mixedStageChord`, whose upper support is `S(s)`, while the central upper track is `Y0(s,false)`. The theorem `compactIncoming_support_eq` proves equality of these supports; it is not a definitional equality.

The universal uniqueness theorem leaves endpoint supports independent from the central tracks, so the exact original mixed regularity types can be supplied without casting their chord membership. A separate preglue presentation may use `Y0(s,false)` at both ends; identifying that presentation with the ordinary `S(s)` presentation would use the existing support-equality theorem. The report correctly distinguishes these facts.

### Selected moving families and both directions

The selected moving `.family` has exactly the type `AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K`, with `O` and `K` the selected-comparison planar preimages of the interior and closed window `(WB.C + 3, WB.H + 1)`.

`retainedData hQ W p s b` is definitionally `(retainedFamily hQ W p s).data b`. The retained `p` and `b` are therefore distinct from the continuation parameter `c`; none is selected again.

The original regularity predicate explicitly uses `NativeCylindricalSelectedComparison.movingLowerTrack`. Its start and finish supports remain independent in the uniqueness theorem, even though `Am = Ap = A`. For `forward = true`, the output support is the outgoing lower brane and the input support is the incoming lower brane. For `forward = false`, these roles reverse. The stored `lower_negative_collar` and `lower_positive_collar` fields identify the endpoint supports by evaluation at `chordStart` and `chordFinish`.

The outgoing lower profile uses the shift `WB.C + 1`; the incoming profile uses `-WB.C - 2`, over the same original physical baseline at `(empty stage, false)`. The selected-comparison and older continuation-data clock/profile/track definitions have the same unfolded formulas. The explicit selected-comparison version is the correct one to cite for the original selected-moving regularity type.

The compact symplectic premise comes from `sphereProductForm_isSymplectic`. The existing selected-moving regularity source contains the product proof `SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic RD)` for its original edge form, supplying the nondegeneracy needed by the generic uniqueness theorem.

## What this review accepts

The new theorem is universally quantified over the actual admissible-family interface, which every constructor stores. Its source-level coverage is therefore stronger than a separately written list of nine applications. It should be described as that all-family theorem. This review does not assert that a new nine-constructor eliminator has been elaborated.

The index-one corollary restricts the stronger all-strip uniqueness result to the supplied subtype. It does not construct an index or prove a Fredholm-index identification. The broad boundary carrier retains the actual central component and the original nonstationary autonomous translation quotient; uniqueness restricts to any allowed index-restricted carrier once that carrier is supplied.

No new prerequisite is needed by these family substitutions. The recorded prerequisites remain `continuation-maps--index-one-broken-convergence` and `continuation-maps--unbroken-limit-convergence`. No manuscript correction is indicated by the checked family mapping.

## Immutable source references

All paths in this table refer to commit `59e0bf14c8c872203a3bc781060c29c121901cfb`. Blob identifiers were returned by the independent GitHub reads and identify the original source bytes; they are not Lean build evidence.

| Path | Git blob SHA |
| --- | --- |
| `JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean` | `437a71684247b54cfaacb09e9cc534dbdb2c4a0a` |
| `JainFirst/Pairwise/NativeSelectedContinuationRegularityOrdinary.lean` | `e64a050c8f12f78851647e7d5c67e30ba1939bfc` |
| `JainFirst/Pairwise/NativeSelectedContinuationRegularityCompactEnds.lean` | `4fab41ba974c83b0f6de9f651aaaa5d1b4cd46e0` |
| `JainFirst/Pairwise/NativeSelectedContinuationRegularityIncoming.lean` | `0915707e8bba8e235941aaaf0aa83e3926f6d147` |
| `JainFirst/Pairwise/NativeSelectedContinuationRegularityCompactSelected.lean` | `f94cfe043957b91128669e42388ff4cbc8b57272` |
| `JainFirst/Pairwise/NativeSelectedContinuationRegularityMovingSelected.lean` | `975e40c78f7a747ade1bd8401c677bc9932c49a9` |
| `JainFirst/Pairwise/NativeCylindricalSelectedComparisonInterfaces.lean` | `8a5a2afe93872640a1ddf724ac0a836127f1183f` |
| `JainFirst/Pairwise/NativeCylindricalSelectedComparisonGeometry.lean` | `e1b3f82a3b3585f94ee2426461fcb57e0479ca19` |
| `JainFirst/Unconditional/ContinuationData/Interfaces.lean` | `9aa106930d7058092e0d088c733b9c2a6cab3d11` |
| `JainFirst/Pairwise/MixedStageEndWeights.lean` | `1aa981513c692ea700310672d78842e04a586a0e` |
| `JainFirst/Pairwise/NativeCylindricalEndsSpectral.lean` | `4edd3df1710bac64f5fb71cdf5790fb071bf1cc4` |
| `JainFirst/Pairwise/NativeCylindricalEndsLagrangian.lean` | `b612f939b789968a1e65a36d20bc66d8643c8f2f` |
| `JainFirst/Pairwise/NativeSelectedContinuationFredholmCompactIncoming.lean` | `f6deddbfc87d086685042fb83e28f9ac3305659e` |
| `JainFirst/Pairwise/NativeCylindricalOriginalEndSplitData.lean` | `26af6e2d52728248d1df8ef09b9ad7f9ad69a143` |
| `JainFirst/Unconditional/CylindricalAlignedMembers/Construction.lean` | `bcb0d60f851885ee1b41c6853f46854268c00346` |

## Unavailable local diagnostic packet: no approval

The local packet `docs/validation/continuation-limit-uniqueness-268b/local-1796852657492461959` and its `LOCAL_VALIDATION.md` were generated after the published proof parent. All my attempted local reads failed when the execution environment disconnected. The three attempted immutable-GitHub reads returned 404, consistently with the parent agent's confirmation that those files had not yet been published.

The packet writer reported manifest SHA-256 `b749df52d8b54b64a3b2fc1b8fe30ba1511e8b23e9bb54f3a6187fc972f22dbb`, 38 files, and 3,107,183 bytes. These are producer-supplied identifiers, not independently verified values. The writer also confirmed that the complete original manifest, receipt, and twelve bounded input-part byte streams were not retained outside the unavailable workspace. I cannot approve the packet, its inventory, or the claimed stable-input check from the writer's successful command output alone.

The described intended scope is appropriately failed-only: one EndComparison attempt, signal 9 after roughly 15.13 seconds, an empty compiler log, reported stable inputs, no fresh outputs, and no accepted roots. The exact cause was not established. These observations remain attributed to the producer until the original bytes can be recovered and verified. A newly reconstructed narrative or a remembered hash would not replace the original diagnostic evidence.

The source-hash companion for the unpublished family-readback report likewise must be regenerated from accessible original sources or its reference removed. This independent source review does not validate that missing file.

## Remaining acceptance gates

No local Lean compiler was invoked for this review. A successful current fresh build of all seven implementations and Audit, the authentic complete actual-origin axiom transcript, full theorem types and key definition bodies, exact source/imported-binary receipts, and independent mathematical/evidence review remain required before any action acceptance or blueprint promotion.
