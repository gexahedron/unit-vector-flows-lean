# Original base and all-stage limiting conservation

Date: 5 December 2026. Branch: `codex/base-limiting-conservation-20261205-33b22`.
Pull request: [#12](https://github.com/gexahedron/unit-vector-flows-lean/pull/12).

**Verification is pending.** This report describes the implemented proof and its independently reviewed mathematical contract. Strict Lean compilation and the exhaustive actual-origin audit must pass before the two action statuses change. The implementation is published as a draft checkpoint.

After the session interruption, the transient local build and its live outputs were no longer available. The committed proof sources were recovered unchanged: the ten-implementation fingerprint remains `f04732fe70046d9fe18e126d1044e2930eceb9e45acf3662b14b73562f229a0a`. The earlier eight-source local review remains a historical observation. Final acceptance is being moved explicitly to a fresh hosted run, with the same eleven strict checks, fourteen recursive source-replay obligations, complete dependency provenance, and actual exhaustive axiom audit. The new candidate evidence must be authenticated and independently checked before any promotion; an earlier diagnostic archive does not satisfy this gate.

The first hosted run, [47597719407](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47597719407), stopped at an inherited `TorusAlgebraBaseChange` interpreter memory limit before any of the eleven new roots ran. Its saved cache records 670 completed project compilations in addition to the pinned external artifacts. Its inherited-candidate archive contains no compiled candidates. The reviewed repair isolates that inherited module with a larger memory allowance and preserves incremental progress only within the same exact source/compiler epoch.

The second hosted run, [47626776705](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47626776705), passed that torus module and completed 316 additional project compilations, reaching 986 project modules plus the 8,292 pinned external modules. It then stopped at the same interpreter memory limit in inherited `StationaryStripRepresentatives`, before any owned strict target or affected replay completed. Its incomplete candidate was rejected as intended, and its exact-source incremental cache was saved. The independently reviewed second repair gives that inherited module the same isolated 10,000 MiB allowance. The [third run, 47628437713](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47628437713), passed that stationary-representative module but stopped at another inherited interpreter memory limit in `StationaryStripTrace`. It had restored the original 8,962-module checkpoint because the legacy exact restore key preceded newer generation prefixes; 451 fresh project compilations brought it to 9,413 modules, including 1,121 project modules. It completed no owned strict target or affected replay and saved its latest incremental checkpoint.

The fourth hosted [run, 47630809739](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47630809739), used workflow commit `fdfc79d67a05101baa8ad48c4529ddfbae540e33`. The trace module passed at its isolated 10,000 MiB allowance. Despite the reordered generation-first restore list, the cache service again selected the legacy 8,962-module checkpoint; the completed log does not establish why. A further 586 distinct inherited compilations brought that run to 9,548 modules, including 1,256 project modules. It then encountered exact interpreter memory exceptions in `TrineKleinHilbertFamily` and the already-running `TrineMaslovTwoMarkedInverse`. No owned strict target or affected replay passed. The incomplete candidate was rejected, and the 290,125,059-byte current-generation cache was saved.

The fifth [run, 47634734963](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47634734963), used workflow commit `49d72d46b34dda176691b6569e4bd24773d4335f`. It again restored the legacy 8,962-module checkpoint, then completed 939 distinct fresh compilations to reach 9,901 modules: 1,609 project and 8,292 pinned external modules. All sixteen eligible inherited memory retries succeeded at 10,000 MiB, each with other workers drained. Both invocation records, the original failed receipt/log bytes and hashes, and unchanged source/configuration/compiler/environment snapshots remain available for independent validation. The first owned strict target, `NativeBaseStageLimitingFredholm`, then hit the 4,096 MiB memory limit. Its complete log contains only the interpreter memory exception; its receipt records the unchanged strict command, stable inputs and exit code −6. The policy correctly refused an automatic retry of this owned target. No owned strict target or affected replay passed, the incomplete candidate was rejected, and the 368,979,699-byte fifth-generation checkpoint was saved. The authenticated [failed receipt and log](native-base-limiting-conservation/hosted-fifth-failure/manifest.json) are preserved as failure evidence, with no successful-compiler credit.

The current sixth [run, 47643328669](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47643328669), uses reviewed workflow commit `5319684cbfc11e3a63c612e1a8a5dd19be8e2807`, tree `85ffb582b8caa471ab3e13b25f9e9ac27d99b7fb`. It gives the exact eleven owned strict targets an initial isolated 10,000 MiB budget while retaining `-j1`, `-DwarningAsError=true` and the prohibition on automatic owned-target retries. It requires the exact saved fifth-generation cache key and checks the actual restored key before any compiler runs. All 23 synthetic tests passed, including an independent rerun; these are code checks without compiler credit. The other 11,597 module budgets, inherited retry policy, Lean sources, action contracts, source/compiler epoch, all-twenty-one freshness requirement and exhaustive-audit gate are unchanged. The actual run passed the exact restored-key guard and entered compilation. The restored/validated module count, strict results and full acceptance remain pending. The exact patch and pre-activation review/tests are preserved in the workflow commit.

After that run started, upstream `59c5006`, incorporated through main `0646e09`, changed `NativeBaseStageRegularProduct` inside the conservation dependency closure to use the new shared retained product choice. The current sixth run continues on its immutable older source; even a successful result would not by itself validate this newly merged checkout. Acceptance on current main requires an explicitly reviewed source-epoch transition and fresh compilation of every newly affected module, including descendants whose intermediate artifact bytes happen to match. The eleven owned Lean files and their implementation fingerprint remain unchanged. No current-source acceptance is inferred from this upstream merge.

The [historical six-source compiler checkpoint](native-base-limiting-conservation/checkpoint.json) preserves the successful receipts and logs from published revision `11ccc4d`, before the retained-frame update `8691c2a`. It grants no current-input, exhaustive-audit or action-status credit; the complete eleven-source gate against the merged dependency versions remains required.

## The gap addressed

The existing proper-stage theorem conserves original energy and the full signed integral class for required index-one and index-two sequences, but it explicitly assumes `stage ≠ ∅`. The compactification consumer also includes the original base datum `P.data ∅`. Consequently, the existing `energy-equality` and `class-stabilization` actions cannot be closed by the proper-stage result alone.

This contribution supplies the base case and combines it with the unchanged proper-stage theorem. It also constructs the actual ordered profiles from one fixed-index energy bound, so the final result does not assume the limiting profiles have already been chosen. The two results concern the original selected family and original positive weight.

The base datum is the product of the selected perturbed local trine datum `F.data aL`. Its Hamiltonian and interior complex structure are retained. The argument does not replace it by a zero-Hamiltonian or round-interior model.

## One initial choice of data and weight

`selectedWeightOrder_with_originalPacket_limitingIndex` strengthens the original joint selector while retaining all of its previous outputs. Before the selector is invoked, it imposes the caps required for the local actual-index construction, the base normalized model, the proper-stage weight and an arbitrary additional positive bound.

The result retains the same `rate`, `δ`, `F` and `aL` for:

- The complete `OriginalLocalPacket`.
- An actual `LocalIndexSystem (F.data aL) δ`.
- The base normalized-model weight cap.
- `StageWeight` for every ordinary member.
- Original product-chord nondegeneracy and `BaseStageNativeAdmissible`.
- The existing realized native base charts with surjective derivative.

There is no second selection of the local datum and no later shrinking of an already retained weight. The selected-weight blueprint statement remains its existing proper-stage statement; the stronger joint selection is supporting evidence.

## The base integer is an actual derivative index

`LocalIndexSystem` retains one certified transport and actual `TrineSpatialSectionHasIndex` witness for each local strip. Existing local results give nonnegative index, positive index for every nonstationary strip, zero index for stationary strips, and the relative energy formula for a matched chain. These are constructed from the unchanged original local packet at the capped weight.

For a full base strip `u`, define

\[
I_0(u)=\sum_{v\in V} I_v(u_v).
\]

Here `u_v` is the literal local restriction of the original full-dart strip. Full energy splits over those same restrictions. For any matched nonempty chain of base strips `u_i`,

\[
E(u)-\sum_i E(u_i)
=\pi\left(I_0(u)-\sum_i I_0(u_i)\right).
\]

The inputs and outputs in this identity are complete Hamiltonian chord paths. They are not represented only by endpoints or discrete labels.

`baseStripNormalizedDerivative_fredholm_index` proves Fredholmness and index additivity for the literal normalized product derivative. The bounded source and target equivalences used in the existing product chart transport the actual local derivatives. `exists_product_native_indexedSection` retains the full realization, original center, original compactified map, actual derivative and its index. Finally,

\[
\operatorname{index}\bigl(D\mathcal F_{C_u}(b_u)\bigr)=I_0(u)
\]

is the theorem `selectedBaseSection_index` for the newly retained actual base section. Thus the index in the energy and concentration proofs belongs to a realized geometric section.

The exact indexed chart is not separately asserted to have surjective derivative. The positivity needed here is already proved using the original local regularity. Existing base native regularity is preserved by the joint selector. This contribution does not separately prove surjectivity or an isolation/index-one bridge for its exact `selectedBaseSection`.

The construction itself uses the existing `baseProductSectionChart` constructor with the retained local charts and radii. That name is parameterized by those inputs; it is not a separately selected canonical base chart. The conservation contracts do not require identification with another base-chart choice. Upstream now closes `local-index-gluing--base-stage` on its shared retained product chart, as described below; that action retains its separate contributor credit. Attaching the exact native quotient and phase-kernel chart needed by `strip-compactness--isolated-index-one` remains separate. No equality with an independently chosen onto chart is assumed here.

Upstream main through `2c8f6d1` contains [the isolated quotient index lemma](../../JainFirst/Native/StripObservedIsolatedIndex.lean), [the base product index formulas](../../JainFirst/Pairwise/NativeBaseStageRelativeIndexAttachment.lean), and [the base energy–Maslov assembly](../../JainFirst/Pairwise/NativeBaseStageRelativeEnergyMaslov.lean). The first gives index one from an actual isolated-point chart on the exact sliced kernel, a normalized translation direction, Fredholmness and surjectivity of that same derivative. The product formulas give index sums and finite-profile deficits under local onto and finite-kernel hypotheses; the product Fredholm theorem used here proves its required index sum without an onto premise.

Surjectivity of a certified `CompletedPhysicalSection` is already available: `BaseCorrection.Onto.baseSectionOnto` applies to every such section of every base strip under the retained `OriginalLocalPacket` and base-model cap. Combined with `exists_baseStage_quotientFredholmSection`, it supplies an onto certified section at the same original weight. Likewise, `nativeBaseMaslov_eq_sum_localIndexDefect` takes local energy identities that our `S.relative_energy` supplies on the literal `localBaseStrip` restrictions, transporting the full chord matches by `localBaseChord`. The relative-chain cap was already included in the initial selector. These interfaces therefore provide the native Maslov link for our retained local index system without a new datum or weight choice. This comparison checks the available theorem statements; it adds no compiled cross-lane corollary or status credit.

Upstream now also proves [base native realized-quotient coverage](../../JainFirst/Pairwise/NativeBaseStageOriginalPacketQuotient.lean). `baseStage_realizedNativeQuotients_of_originalLocalPacket` covers every quotient point for every full base chord pair by a realized slice at the original weight. Its ambient end jets are derived from the supplied original packet, and its packet and base-model-cap hypotheses are exactly among the conclusions retained here. The existing base coverage action is therefore Formalized; applying its theorem to our selected witnesses needs no additional rate cap or local selection.

The new [shared retained product choice](../../JainFirst/Pairwise/NativeBaseStageRetainedProductChoice.lean) names one `Q.chart` and `Q.center` for each strip, retaining its local charts, local models, radii and exact derivative data. The revised original-packet base regularity theorem returns this same choice. [Relative registration](../../JainFirst/Pairwise/NativeBaseStageRelativeRetainedRegistration.lean) attaches regularity, Fredholmness and the full source-minus-matched-chain Maslov identity to that literal `Q`. The [registered initial selector](../../JainFirst/Pairwise/NativeBaseStageRelativeInitialOrdinarySelection.lean) imposes its relative-chain cap before its one original packet call. Thus the original base relative-index action is now Formalized upstream without choosing an unrelated chart for the relative law.

For compatibility with our separate `LocalIndexSystem S`, the universal `LocalRelativeChainEnergyIndexAt` premise must be distinguished from `S.relative_energy`, which concerns only `S`'s selected indices. Obtain the uniform relative-chain cap `κR` before our selector and supply `min κR βOther` as its arbitrary positive cap; `βOther` may already be the stronger all-strip picking cap. The resulting literal `δ`, `F` and `aL` then satisfy the universal relative law. `originalLocalPacket_nativeFields` supplies the original acceptance and off-centre witnesses, and `registerInitialBaseProductChoiceRelativeEvidence` registers their common `Q` without a second packet selection.

That universal law also gives a direct numerical comparison: for each literal local strip, compare its `S` index with the certified index of the corresponding retained factor by taking the one-element matched chain consisting of the same strip. The energy difference is zero, so the two indices agree. Summing and applying `retainedProductChoice_fredholm_index` and `selectedBaseSection_index` identifies the product indices. This is a source-checked, uncompiled corollary route; it asserts no equality of the two chart choices and gives no additional proof credit here.

The remaining isolation attachment concerns an actual native quotient chart on the phase kernel of this same `Q`, or a suitable comparison with the certified completed section whose realized quotient is already available. `RetainedBaseRelativeEvidence` has no quotient-chart or isolation field. `Analysis.index_eq_of_local_section_morphism` remains an available index-transport theorem when actual commuting equations and invertible coordinate changes are supplied. The limiting conservation contribution does not itself construct that quotient attachment or identify `selectedBaseSection`, `Q.chart` and the certified completed section.

## The original global profiles and the index-two disc

The proof uses the supplied global `ActualStageSelectedProfile` family, its original subsequence and its original centers. It does not extract a separate subsequence for each vertex factor.

The actual all-stage concentration budget and the base relative-energy formula imply the following conclusions.

| Source index | Consequence for the original selected profiles |
| --- | --- |
| One | Concentration is absent; the nonempty selected chain has one principal level. |
| Two, with concentration | The chain has one stationary principal strip and one boundary concentration point. The full source chords agree, the principal energy is zero, and every source strip has energy `2π`. |

The index-two disc alternative is essential. The proof does not claim that base index-two sequences are bubble-free.

`base_criticalBoundaryProfile_of_selected` constructs the existing `CriticalBoundaryProfile` contract from exactly that selection. The existing physical first-disc, punctured-body, marked-node, rectangular-neck and integral-class theorems are stage-unrestricted once this contract is supplied. They therefore produce an actual original-boundary disc, with its boundary label and orientation, for the base configuration as well.

## Energy and the full signed class use one final limit

`base_lowDim_selected_conservation` constructs one final restriction `τ` and one optional actual boundary disc `b`. If concentration is absent, `τ = id` and `b = none`. In the concentrating case, `τ` is precisely the physical first-disc witness's `w.sub`.

The final source subsequence is `σ ∘ τ`. The principal maps and complete ends are unchanged, and the original ordered convergence, including every chart-jet clause, restricts to the same centers `cᵢ ∘ τ`.

For this one choice, every source energy satisfies

\[
E(u_n)=\sum_i E(p_i)+E(b),
\]

and the final source sequence has eventual full integral-class equality

\[
[u_{\sigma(\tau(n))}]
=\sum_i[p_i]+[b].
\]

The zero optional disc contributes zero energy and class. In the nonzero case, `[b]` is the genuine original boundary-labelled `PolygonClass`. The statement is not only an energy or degree equality. The original coefficient character can be applied to this same class without changing the boundary label, orientation or selected subsequence.

No energy equality, class equality, concentration exclusion, physical bubble, body, node, neck or stable-building certificate is added as an unproved premise.

## The all-stage construction

`retainedAllStageIndex` uses `I₀` at the base and the exact existing `selectedSection` derivative at every proper stage. `retainedAllStageIndex_base_actual` identifies its base branch with the actual constructed base derivative. `retainedAllStageIndex_proper` retains the proper-stage section without alteration.

`allStage_lowDim_selected_conservation` combines the two branches. Its proper-stage regularity input is the existing `RetainedRegular` contract for the same member and weight. Its local index system is supplied by the strengthened initial selector above.

The extraction producer is also explicit. `base_fixedIndex_uniform_energy_bound` uses the finite carrier of complete base chord pairs and equality of energy within each inhabited fixed-index fiber. It does not assume that the strip or quotient carrier is finite. Combining this bound with the existing proper-stage bound yields one nonnegative bound before the stage, full chord pair and source sequence are chosen.

`allStage_orderedSelectedProfiles` uses the original member's extraction theorem to choose one positive cost `χ` for every stage. `allStage_lowDim_conservation` then returns the actual ordered profiles and their common final energy-and-class witness for every required index-one or index-two sequence.

## Compatibility with the completed correction family

The merged [base correction](base-stage-correction-referee.md) and [recovery applications](stage-recovery-applications-referee.md) supply exact retained base-exterior surjectivity, a common all-stage correction family and all six native recovery applications. These accepted upstream results are preserved here.

Their hypothesis-form constructors, `BaseCorrection.stageCompletedCorrection` and `Recovery.allStageCorrectionFamily`, consume the same original packet, `BaseModelWeightCap`, original weight below that cap, member `P` and `StageWeight` retained by the stronger limiting-index selector. The required `AllStripsRegular` follows from the existing `RetainedRegular` input through `surjective_selectedSection_of_retainedRegular` on the same `P` and weight. Apply those constructors directly to the retained witnesses; an additional order-of-choices selection is unnecessary.

The upstream family retains its actual broken-pair carrier, the current selected `retainedFrames`, literal proper-stage corrections within the current revision, and one base choice. Its energy and class-addition theorems concern the generated gluing strips. The present contribution takes an arbitrary original fixed-index source sequence. Its producer constructs the ordered profiles; its selected-profile conservation consumer retains the supplied source sequence and profiles. These limiting constructions are independent of the choice of a correction family.

Upstream `8691c2a` now chooses `retainedFrames` through `NeckContinuity.retainedFramesOf` from `existsNeckContinuousRetainedFrames`. The theorem `retainedFrames_neckContinuous` proves ambient preglue, transport-matrix, alignment and true first-jet continuity for that exact selected family, at the same member and original weight. This is a new choice across revisions, with no equality to the earlier selected frames asserted. Within the current revision, the correction and recovery constructors use these same current frames. Continuity of the literal chart-coordinate trace planes and of the correction zeros remains separate, as does construction of a coherent collar family.

That accepted correction family is a pointwise choice of zeros, without a continuity theorem for those correction zeros. The [current collar design decision](../coordination.md) calls for a coherent family over the same retained frames; its choices need not be the pointwise `AllStageCorrectionFamily` choices. The limiting-sequence theorem here does not identify those families or impose the latter structure's `proper` field on a future collar.

The upstream [general-family interface](../../JainFirst/Unconditional/StageGluing/Recovery/General.lean) now supplies `PairCorrectionFamily` and `StageCorrectionFamily`. `AllStageCorrectionFamily.toGeneral` forgets `proper` while retaining the literal inverses, corrections and native strips. The [general recovery invariants](../../JainFirst/Unconditional/StageGluing/Recovery/GeneralInvariants.lean), including `General.recoveryProperties`, apply to the supplied general family with the stated finite-carrier input. Downstream gluing invariants can therefore consume their actual chosen zeros. These interfaces do not assert continuity of the supplied correction zeros; constructing a coherent collar family remains separate.

The completed [cylindrical end-family weight cap](../../JainFirst/Pairwise/NativeCylindricalCommonWeightPicker.lean) is preserved as a separate contribution. It now includes actual compact-member physical and final-frame spectra at the same gap, retained final-frame rates, actual cylindrical-member spectra and rates, every-certified-product-frame Fredholm windows, both end-weight properties, the three planar crossing bounds and the existing seed continuation cap. Upstream also supplies [selected diagonal regularity](../../JainFirst/Pairwise/NativeCylindricalSelectedDiagonalRegularity.lean) and [common regular cylindrical member selection](../../JainFirst/Pairwise/NativeCylindricalSelectedAllStripRegularity.lean). Those contributions preserve the literal packet, positive weight and selected profiles; their separate proof credit includes discharge of the regularity condition in the positive-residual-chain-index action. The newly merged selected-comparison families below retain those same members. Their analytic section/weight attachment, geometric area bound and uniform long-neck comparison homotopy remain separate.

The completed cap can be combined with the limiting-index selector by obtaining its positive bound `β` before the selector and supplying it as the selector's arbitrary additional cap. For the full regular-member construction, use the stronger `exists_completeAllStripPickingCap` at this initial step: it includes the stationary and cross-regularity cap as well as the complete cylindrical cap. Its universal conclusion applies to the resulting literal `δ`, `F` and `aL`, retaining the local index system, original packet and base-model bound while providing `OriginalPacketCylindricalWeight`, stationary regularity and cross regularity for every end parameter.

Under the stated nonempty-open end-parameter and `CollarEscapes` hypotheses, `selectedDiagonalRegularity_residual` provides one admissible `pStar` in the prescribed open set. `selectionWindows_of_jointWindowWeight` then produces its retained selection windows `S` at the same positive weight. Finally, `select_regularMembers_at_retainedWeight` chooses one `bStar(s)` in each prescribed nonempty stage-parameter open set, regular for both required outgoing and incoming profiles. In its fixed-witness form the theorem preserves an already supplied `p` and `S`, subject to its explicit weight, end, stationary and cross-regularity premises. An older weight known only to satisfy the earlier common cap is not automatically upgraded to these stronger premises. This source-checked composition makes one initial packet selection and no later weight change; it is not an additional compiled cross-lane theorem or proof credit of this contribution.

The [selected-comparison contribution](selected-cylindrical-comparisons.md), merged in upstream PR #19, constructs both comparison directions at every literal retained member. `NativeCylindricalSelectedComparison.exists_retained_families` therefore applies to the already chosen `pStar` and `bStar(s)`, with no new regular-member choice. Its actual admissible families have the original full endpoint collars and retain the entire selected complex structure. Confinement uses only exterior planar splitting and the single enlarged buffered window. The lower and full end-fibre readbacks use the same end parameter and final frames. `retained_family_curvature_bound` supplies constants before the auxiliary parameter and every full native solution; its bounded-ball corollary gives one curvature allowance. These source-checked interfaces preserve this other contribution's separate proof credit.

That upstream contribution also corrects the manuscript's comparison-energy paragraph. Once compactly supported auxiliary Hamiltonians are admitted, energy is area plus the curvature integral, with vanishing endpoint terms here; the proved bounded-ball allowance must be added to a geometric area bound. The paper now explicitly requires a uniform total curvature allowance as the two transition regions separate. A bound for each fixed neck does not establish that uniform homotopy bound. The updated selected-comparison action likewise records exterior rather than global splitting and the larger buffered confinement rectangle. Our original-energy conservation proof retains its existing Hamiltonian and energy identities and introduces no comparison-energy premise. The upstream TeX, PDF and reference metadata are preserved.

At the previous reviewed main `fff67f1`, the thirteen additive Lean modules after `25c6a09` lay outside the conservation dependency closure, and all 3,316 project source hashes and three configurations still matched the immutable hosted proof source. The shared-product change through `0646e09` adds eleven modules and changes `NativeBaseStageRegularProduct` inside that closure. Its three newly reachable imports and affected descendants require the fresh replay described above. The six subsequent selected-comparison modules through current main `2c8f6d1` are additive and outside the conservation closure. Frozen graph geometry and the three conservation-related node contracts remain unchanged; the upstream comparison contract and manuscript corrections described above are preserved explicitly. The diagonal, all-strip regularity and base relative-index actions retain their original contracts; the positive-residual-chain-index action retains its statement, assumptions and prerequisites after discharge of its regularity condition. Before our two actions are integrated, the current graph has 608 actions and 1,404 arrows: 498 proved, 106 open and 4 conditional.

## Verification and action scope

The contribution consists of ten additive implementation modules and one exhaustive audit module. The audit requires 35 named public heads with their exact originating modules and declaration kinds, enumerates every declaration originating in the ten implementations including private and generated declarations, and rejects recursive axioms other than `propext`, `Classical.choice` and `Quot.sound`.

The independent [mathematical and source review](native-base-limiting-conservation-review.md) records the exact source fingerprint, paper fit and consumer boundaries. Strict compilation, exact source/import/configuration/artifact receipts and the resulting declaration totals will be attached before acceptance.

The acceptance gate requires fresh compiler runs for every module transitively affected by the retained-frame, retained-interface, all-stage-core and subsequent shared-product source changes. Each such run binds the complete recursive source graph, configurations and compiler before and after compilation. Equality of an intermediate artifact's bytes is insufficient: a changed transitive definition can otherwise leave a stale descendant receipt apparently reusable. The policy, all affected receipts and logs, and the verifier are retained with the final evidence. The active sixth run's older source epoch forces eleven owned roots and fourteen affected modules, a union of twenty-one. The reviewed current-source transition expands this to twenty recursive replays and twenty-seven distinct fresh modules, preserving all twenty-one older obligations. Its complete dependency closure has 11,611 modules: 3,319 project and 8,292 pinned external modules. The final evidence must preserve the forced modules' six actual output parts and the complete source, dependency-artifact, receipt, log, transition and provider inventories for independent checking.

After those gates pass, exactly `energy-equality` and `class-stabilization` are eligible for promotion. Their statements, assumptions and existing mathematical prerequisites remain unchanged. The approved frozen graph geometry at the current integration baseline is preserved, including the newer proper/base native-quotient split and cylindrical diagonal contribution. Current active records and historical proof credit are retained; retired action records are not reactivated.

The result does not construct the full compactified moduli spaces, actual broken or disc collar coverage, collar coherence, the geometric weighted square identity, or the final common finite-count witness. Those actions remain separate. The completed upstream exterior-surjectivity, correction-family and recovery results retain their own proof credit. The full Jain theorem remains open.

The independent review found no manuscript correction needed for our limiting-conservation statements. The selected-comparison manuscript correction was supplied upstream in PR #19 and is preserved here, with its regenerated PDF and reference metadata. This contribution adds no further manuscript edit. The parallel cylindrical, aligned-reference, disc, continuation and boundary-coefficient sources retain their separate ownership and proof credit.
