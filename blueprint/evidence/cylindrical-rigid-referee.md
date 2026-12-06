# Referee review: original cylindrical rigid finiteness

**Action:** `cross-block-equation--rigid-finiteness`.  
**Review date:** 6 December 2026.  
**Source review:** complete for the snapshot below.  
**Machine verification:** pending the complete exact-source strict build and comprehensive audit; this draft does not certify their completion.

## Verdict and exact scope

The reviewed construction matches the unchanged action: for every ordered pair of distinct complete original chords of the selected zero-Hamiltonian cylindrical datum, the entire full-index-one native strip carrier modulo longitudinal translation is finite. The new `indexOneQuotient` is a subset of the original `Floer.StripModuli` defined by existence of an actual nonstationary full-index-one representative. It contains every such original orbit and has no energy cutoff, class restriction, finite cover, chosen finite subcarrier, or replacement topology.

The strongest public applications are `retainedData_outgoing_indexOneQuotient_finite` and `retainedData_incoming_indexOneQuotient_finite`. They use the literal original `retainedData hQ W p s b`, its original embeddings and complete chord carriers, the supplied physical-family selection, and the same positive weight. The incoming theorem assumes exactly `edge ∉ s`, including `s = ∅` and every stage before that chosen edge is replaced. It includes both crossing fibres and all their cross-fibre strips. The outgoing theorem applies at every original stage.

The appropriate scope of status credit, once the machine gate passes, is **Conditional** on the existing actions `cross-block-bubbles--relative-chain-energy-index` and `cylindrical-test-curves--all-strip-regularity`, applied to the same selection and datum. This is a complete deduction of the present finiteness action from those retained inputs. It does not instantiate the unfinished simultaneous regular/EI member selection, prove the weighted index-two boundary, construct the final off-diagonal matrix, or establish an unconditional Jain theorem.

## Review independence

The `frontier_review` subagent authored the isolation implementation and its focused audit. It independently read the concentration, single-profile, literal-product, neck, convergence, finiteness, and retained aligned-member implementations, and the comprehensive audit contract. The `paper_gap_scout` subagent independently read the isolation implementation and focused audit, as well as the neck/convergence arguments. The root agent reviewed the exact final retained-data consumers and their geometric instantiations. Thus the isolation review is attributed to a different author rather than presented as self-review. Machine verification is the separate responsibility of the build agent and is recorded in the accompanying certificate.

## Mathematical checks

1. **The index-one no-bubble application is proved.** The concentration argument does not instantiate the pre-existing index-two-only `ProfileBubbleMass` premise at index one. It reruns the actual local first-bubble cost and separated retained-profile footprint budget for any constant full source index below two. The original relative chain energy-index identity gives a loss of at least two in the chain index. Surjectivity of the same selected weighted operators makes every retained level's full index nonnegative, yielding the contradiction at index one. The shift/subsequence theorem preserves the selected full index via the existing same-energy/index identity.

2. **The single profile and its energy are conclusions.** Selected concentration mass excludes every selected concentration point. Essentiality then makes each selected level nonstationary. The zero-cost case of the actual footprint inequality supplies only an energy inequality; it does not assume energy conservation. Positive integral indices of nonstationary regular levels, together with the original relative identity, force exactly one level. The empty-family case would force a stationary source strip and contradict the distinct original full chords. The full chord equalities come from the confined endpoint matching theorem. The sole level's index one and exact source energy are then derived from the same chain identity.

3. **Both entire exterior necks are controlled.** The noncompact target is never supplied with a `CompactSpace` instance. The actual compact confinement set makes `L₀ ∩ K` compact. Closedness of the upper label and discreteness of actual intersections turn the analytic small-window width estimate into control of each entire connected compactified exterior half-strip, anchored at its original chord. The four local parameter/tail helpers introduced during import narrowing are elementary consequences of the original strip-parameter homeomorphism and uniform convergence of the original continuous curry map to its full endpoint chord; they introduce no decay or compactness premise.

4. **Convergence uses the original topology.** Actual moving body cuts, the two complete neck estimates, and the limiting strip's own tails cover the full compactified source. The bad-subsequence argument retains the already selected profile and centres. The native strip topology is the original topology induced by its compactified map, and the quotient map is the original translation quotient. Retargeting endpoint proofs preserves the literal physical map. The final index of that same-ended strip is recovered from equal physical energy and the same relative chain identity, rather than from an assumed invariance of an arbitrary dependent cast.

5. **The actual index-one limit is isolated.** The selected profile supplies common-rate end readout jets for every same-ended strip. `LevelRegular` supplies the exact weighted section, its derivative and reference-index identity. Its physical-slice certificate supplies the genuine nonzero translation jet and kernel membership. Restricting that onto full-index-one operator to the normalized phase gives an onto index-zero operator, which isolates zero in the full phase zero set. The represented phase-zero carrier embeds into that zero set, and the existing actual weighted quotient homeomorphism transfers isolation to an open singleton in the entire original native quotient. No quotient smooth atlas, pre-assumed isolation, or alternate operator is used.

6. **Finiteness is on the full carrier.** An infinite `indexOneQuotient` would contain an injective natural-number sequence. Choosing actual representatives, the preceding construction gives a strict subsequence converging in the original quotient to an actual index-one limit. Its open singleton makes the subsequence eventually equal to that point, contradicting injectivity. This argument also handles empty fibres without choosing a reference strip in an empty carrier.

## Original geometric inputs and the retained margin

The aligned-member applications derive zero Hamiltonian, the compact confinement set `commonWindow (bufferedWindow W)` times all compact sphere factors, the original closed Lagrangian graph embeddings, full chord finiteness, and actual tangent complementarity. The first-bubble cost comes from the original moved-lower and remaining-factor even-period theorems and the trace geometry. The narrowed raw period theorems state precisely the unfolded `FactorEvenPeriods` contract: an even integral character whose value times π equals the actual smooth-disc area. No compactness interface or bubble-cost premise survives in the two retained-member heads.

The numerical witness `hηr : η ≤ r` must be retained for an arbitrary supplied `MixedStageCobordismRelativeUniformFamilySelection`. That dependent function does not itself contain a field asserting this relation and can even be vacuous. The witness is already exported alongside the same original selection by:

- `JainFirst.Pairwise.exists_mixedStageCobordismRelativeUniformSignedIndex_eq_disc` in `MixedStageCobordismRelativeUniformSignedIndex.lean`;
- `JainFirst.Unconditional.CrossBlock.exists_selection_chainIndex_eq_maslov`;
- `JainFirst.Unconditional.CrossBlock.exists_selection_relativeChainEnergyIndex_of_pairMonotone`;
- `JainFirst.Unconditional.CylindricalAlignedMembers.joint_familySelection_exists` and, for an already retained weight, `joint_selection_cap`.

The last theorem exports `δ < η ∧ η ≤ r` with the joint family selection. The new proof uses exactly that inequality to feed the original weighted inverse. It neither shrinks δ nor selects another family or datum. The margin is therefore an existing selector witness, not a further unproved analytic action.

## Manuscript and downstream consumer correspondence

The reviewed file `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` explicitly defines rigid strips as nonstationary full-Fredholm-index-one strips modulo longitudinal translation. Its `eq:fixed-index-energy` discussion derives one energy at fixed endpoints/index and combines compactness, regularity, and index restrictions to obtain finite rigid counts. The new carrier and argument match that statement. No manuscript correction is required by this contribution. This is a review of the present argument, not a claim that the entire manuscript has been checked.

There is a separate downstream interface which this action does not close. `JainFirst.NativeInterface.V2.CountProblem.Rigid` in `Counts.lean` is the index-zero part of its supplied family problem, with actual derivative realization required by analytic acceptance. In contrast, `Geometry.Rigid` and `UnaryStripRigidEquivalence` use topologically isolated orbits, and the existing cylindrical diagonal-count adapters use `Floer.SplitProduct.IsolatedStrip`. Those are distinct definitions.

The active `cross-block-equation` node currently points to the algebraic `TwoBlockAcyclicity` source; its full native geometric off-diagonal count assembly remains open. The active `end-blocks` evidence already records the outstanding rigid-index identification. To reuse its isolated-carrier adapters for the index-one cylindrical matrix, the converse isolated-to-index-one implication still needs proof. The present weighted quotient theorem parametrizes represented zeros and cannot itself establish that every nearby completed zero is represented by a smooth finite-energy native strip. The proper-stage analogue first proves that full recovery statement before applying the forward-slice index criterion. The present contribution proves index-one-to-isolation and full index-one finiteness; it makes no claim that the broader isolated carrier is finite.

### Unproved handoff: the cylindrical converse

This is a concrete future proof route, **not an additional theorem, action claim, or status credit**. It needs recovery for every zero in a sufficiently small open neighbourhood of zero in the same completed section. It does not need a full Banach/native inverse or a zero-set homeomorphism onto an open native neighbourhood.

Fix the exact `C : CobordismFixedBoundarySpatialSectionData A T δ planes` supplied by the existing `LevelRegular` witness. The same `C`, its `S.map`, derivative, original positive `δ`, and complete endpoint chords must remain fixed. The following attachments are still to be implemented and checked.

| Required attachment | Existing API and precise remaining work |
| --- | --- |
| Weak equation of every zero | `SpatialStripTube.spatialSection_zero_isWeakCauchyRiemannOn` in `SpatialStripWeakCR.lean` applies directly to the coefficients of `C.sectionMap`, using `C.background_mem`, `C.principal_smooth`, `C.zerothResidual_smooth`, and `C.baseResidual_zero` after rewriting `C.zerothResidual_eq`. No native representative is an input. |
| Literal geometry and smoothness | Instantiate `NativePairedCompletedZero.AmbientGeometry` with the original inclusion, `C.O`, `C.normalize`, the existing `spatialAmbientStructure`, and zero Hamiltonian field. Prove the coefficients at `(C.background w, x)` equal `C.S.pairPrincipalInFrame A w x` and `C.S.pairZerothResidualInFrame A w x`. Build `PhysicalReadout` from `T.smoothReadout`, its globally smooth formula, `T.exact_readout`, `T.readout_deriv_injective`, and `cobordismFixedBoundary_globalReadout_left`. The smooth physical features and `C.background_exact` provide the joint coefficient smoothness. The actual lower/upper Lagrangian embeddings, their half-dimension identities, the original trace planes and `T.lower_exact`/`T.upper_exact` provide the boundary input. Then `NativePairedCompletedZero.completedWeakZero_regular` proves smoothness of both the same coordinate representative and `C.S.map b`, equality of the original raw jet, core membership, and the original pointwise PDE. |
| Full ends and boundary support | `SpatialStripTube.map_at_start` and `map_at_finish`, together with `C.centre`, preserve every point of the original full chord paths. The trace argument gives both finite boundary sides; continuity and the fixed ends extend these to the entire compactified edges. These are geometric readbacks, not new asymptotic or native-solution assumptions. |
| Finite energy | `NativePairedCompletedZero.completed_value_and_velocity_memLp_two` gives unweighted L² of the recovered coordinate value and its true longitudinal derivative from the **original positive** `δ`. `memLp_reference_subtracted_velocity_two` transfers this to the actual ambient readout once its reference longitudinal derivative is L² and the feature derivative is bounded. The compact feature range comes from the original compactified strip; the derivative bound is available through `C.background_exact` and the bounded `C.background`. The reference L² can be derived from the exact weighted translation jet in `hC.physicalSlice hn`, `memLp_unweightedStripJet_two`, and the bounded original frame matrix, or from the retained end-readout decay and `JainFirst.Analysis.memLp_strip_of_exp_decay`. The needed form estimate is **already generic**: `JainFirst.Unconditional.CrossBlock.Confined.exists_abs_eval₂_le_ambient_tangent_product_confined` in `Compactness/DensityBound.lean` bounds the original form by embedded tangent norms on any compact image, without a native-strip premise. Combine it with `Floer.stripDensity_eq_tame_square_of_equation`, `spatialAmbientStructure_apply_inclusion`, a compact bound for the actual ambient structure on `Icc 0 1 × (i '' range q)` for the compactified map `q`, and `stripDensity_continuousOn_of_equation`. This leaves a pre-Strip L²-to-finite-energy assembly, not a new cylindrical product-form estimate. The same file's `exists_nativeComplexDensity_le_gradient_sq_confined` already assumes a `Strip` and must **not** be used to construct that strip's finite-energy field. The sphere-product-only finite-energy theorem also does not directly apply; no compactness of the whole cylindrical target may be assumed. |
| Converse index from forward topology | After assembling the actual `Strip A input output` with map exactly `C.S.map b`, use `SpatialStripTube.continuousOn_map`, `injOn_map`, and `exists_open_region_map_nonstationary_of_strip` on the same small neighbourhood. `exists_continuous_injective_nonstationary_representation` in `SpatialStripRepresentationTopology.lean` illustrates this assembly, but its stated premise covers the full tube region, so a locally restricted version or its short proof is needed here. Construct the original physical phase directly with `exists_mixedStageCobordismRelativeActualPhase u C hδ.le orbit hNe hRaw`, then apply `NativeInterface.V2.exists_stripPhase_forwardSlice` and `Native.StripAnalysis.stripIndex_eq_one_of_forward_slice`. `LevelRegular` and `hC.physicalSlice hn` supply the onto Fredholm derivative and its actual nonzero kernel orbit. This direct phase construction needs no common end-readout rate or `η ≤ r` premise from the weighted inverse. Isolation in the original quotient then forces that same derivative's full index to be one. |

There is a specific radius issue to retain in this handoff. The exported `CobordismFixedBoundarySpatialSectionData` contract states `C.S.compactTube = T.tube` but does not state `C.S.radius ≤ T.radius`. Consequently, the existing fields alone do not justify `T.exact_readout` throughout the entire original `C.S.region`. Restrict the **same** section to the open neighbourhood `‖C.S.fullBoundedValue b‖ < ρ` with `0 < ρ ≤ min C.S.radius T.radius`, and intersect with the actual phase and nonstationarity neighbourhoods. This supplies every needed tube readback on the retained ball without changing the state space, weight, section, derivative, datum, or endpoint paths. The forward-slice theorem is local and therefore needs no stronger global-radius assertion.

An additional read-only API check found no existing cylindrical theorem proving arbitrary completed-zero recovery in the current checkout. The similarly named `exists_cobordismFixedBoundary_actualCoreRecovery` and `exists_nativeCoreRecovery` recover weighted states **from already smooth native maps or strips**. `supportedParameterizedStateResidual_eq_physical` requires a smooth coordinate field and its raw-jet identity; the joint realization theorems likewise retain core/representation premises. `exists_nativeStrip_of_completedPhysicalZero` is a genuine all-zero theorem, but is specialized to `CompletedPhysicalSection` on the compact sphere-product stage target. These APIs do not discharge the missing cylindrical recovery assertion.

The smallest useful new consumer contract is therefore: for the exact regularity witness `C`, produce `N` with `IsOpen N`, `0 ∈ N`, `N ⊆ C.S.region`, and `∀ b ∈ N, C.sectionMap b = 0 → ∃ v : Strip A input output, v.map = C.S.map b`. Its implementation can be divided into the regularity/readback attachment above and the generic pre-Strip energy lemma: for a smooth compactified map `q` solving the original equation, L² of `∂s(i ∘ stripMap q)` implies `IntegrableOn (stripDensity A q) openStrip`. The latter uses the existing confined form estimate and ambient retraction; it has no finite-energy, native-strip, or compact-target premise. Once these two attachments are checked, the remaining forward-topology and index assembly uses the already proved APIs in the table.

Once these attachments are proved, combining this converse with the present index-one-to-isolation theorem can identify the cylindrical index-one and isolated carriers. That downstream identification and its count transports remain unproved in this contribution.

## Audit and verification contract

The comprehensive `NativeCylindricalRigidAudit` requires nine implementation owners as direct public imports and direct import-all imports. It checks all 28 required public heads (27 theorems and one carrier definition) for export visibility, exact origin, nonprivate status, and declaration kind. It enumerates every declaration originating in those modules, including private and generated declarations, and recursively permits only `propext`, `Classical.choice`, and `Quot.sound`. The focused isolation audit separately passed on its current source: 12 originating declarations, 8 private/generated declarations, and 3 required public theorem heads, with only those three standard axioms.

Acceptance of this source review requires `cylindrical-rigid.json` to record `validation.complete = true` for the exact eleven source hashes below, with fresh strict checks of all eleven new roots and the actual current compiler binary hash. The announced inherited-import exception below additionally requires `upstreamImportCleanup.complete = true`, its exact post-edit source hash, four separate fresh strict auxiliary checks, and current successful receipts for its complete affected reverse-consumer closure. Until all these gates succeed, no complete-package verification or status promotion is certified by this report.

Inherited dependencies may use separately recorded exact source/config/import/output/log cache receipts. Historical receipts that recorded the same pinned compiler executable path but no historical compiler binary hash are tagged `legacy-compiler-path-exact-input-reuse`. Their evidence is not upgraded to binary-hash provenance. This report does not claim that every inherited dependency was freshly rebuilt or kernel-rechecked during this lane.

### Announced inherited-import exception: machine checks pending

There is one explicitly coordinated exception to the otherwise additive eleven-source contribution. In the existing `JainFirst/Unconditional/CrossBlock/Mass/BubbleCostSphere.lean`, the current change makes exactly this public-import replacement:

```diff
-public import JainFirst.Unconditional.Extraction.BubbleEnergy.SelectedBubbles
+public import JainFirst.Native.BlockC2SphereDegree
```

The initial deletion-only version failed strict compilation: exported theorem statements use `riemannSphereOrientation`, whose existing import-all access was private after removal of the broad public import. Lean identified `JainFirst.Native.BlockC2SphereDegree` as the required public owner. The failed deletion receives no proof credit. Its correction retains the narrow public owner together with the existing import-all, rather than reinstating the selected-polygon extraction dependency.

The `frontier_review` subagent independently checked the replacement against the saved original source: changing this one line reproduces the entire current file byte for byte, so every declaration, theorem statement, proof body, and other import is unchanged. `Native.BlockC2SphereDegree` publicly defines the same `riemannSphereOrientation`, degree, and integral normalization used by these statements and proofs. Positivity still comes from `JainFirst.Unconditional.CrossBlock.holomorphicSphere_area_pos` through `BubbleCostLower`, `BubbleCostUpper`, and `Mass.AreaPositivity`. The normalized cycle and integral comparisons retain their `J0TriangleSphereArea` imports, including the private lemmas accessed by import-all; the lower-label geometry and planar contraction retain their own imports. This correction supplies the required public visibility without changing the sphere-cost argument or adding a mathematical premise. Its strict retry is still pending.

Because the replacement changes public re-exports, proof-body review alone does not establish that all downstream imports remain sufficient. The reviewed inventory identifies 15 affected modules, including the changed owner. The identifier scan is preparatory evidence only. Acceptance requires successful current compiler receipts for that entire reverse-consumer closure, recomputed against the current repository, and these four fresh strict auxiliary roots:

| Auxiliary strict root | Purpose |
| --- | --- |
| `JainFirst.Unconditional.CrossBlock.Mass.BubbleCostSphere` | Check the changed import context against all unchanged sphere-cost proofs. |
| `JainFirst.Unconditional.CrossBlock.Mass.Audit` | Check the existing mass/bubble-cost consumer and its audit. |
| `JainFirst.Unconditional.CrossBlock.Compactness.AuditP9` | Check the existing confined compactness consumer and its audit. |
| `JainFirst.Unconditional.CrossBlock.NodeSummaryAudit` | Check the downstream cross-block summary interface and its audit. |

All four auxiliary checks remain pending in this source-review draft. They are separate from the eleven new strict roots and from the nine implementation owners, 28 required public heads, and originating-declaration totals of `NativeCylindricalRigidAudit`. The inherited source hash belongs in the separate `upstreamImportCleanup` certificate record; the primary eleven-file source snapshot below is unchanged.

| Inherited source state | SHA256 |
| --- | --- |
| `BubbleCostSphere.lean`, original broad public import | `1a359530be1ee4a355dc9c96c95ef8d411d1297b2dad0535001942b85531a82d` |
| `BubbleCostSphere.lean`, rejected deletion-only attempt | `560d0eac0905261fcc46ed142e8765233ee5b8eb91b99a512d73a73994aadb7c` |
| `BubbleCostSphere.lean`, reviewed narrow public-import replacement | `8f141606c97c1cd27ad7a8790ea4346a52513bf2abd43eb0c514712c00ae69e8` |

## Reviewed source snapshot

The table is the exact current source-review snapshot. It must be refreshed after any compiler-driven source change before this report can support publication.

This review includes the corrected `nonneg_of_mul_nonneg_right` application with `Real.pi_pos` in `Profiles`, the compactness comment in `Finiteness`, and `Aligned`'s explicit `SmoothEmbedding.coe_ofIsSmoothEmbedding` rewrites and clarified incoming condition `edge ∉ s` (including `s = ∅`); the rewrites match the existing FactorContracts bridge and retain the same embeddings and theorem statements.

The `Necks` review also covers explicit `chordStart`/`chordFinish` endpoint forms and a direct public import of the existing `Strip.longitudinalWindowMass` owner, with no theorem statement changes.

The `paper_gap_scout` subagent independently reviewed the corrected final `hw` block in `Convergence`. It first removes the nonstationarity subtype with `tendsto_subtype_rng`, then uses the original topology induced by `Strip.map`. The public `shiftNativeStrip_map` and `Strip.longitudinalShift_map` equalities identify both map sequences with the same `compactStripShift (c n) (u n).map`, so the proof uses the existing `hMap` without unfolding hidden wrappers, changing the topology, or choosing new centres or a new limit. The subsequent continuous projection and shift-invariance equality concern the unchanged original quotient. No theorem statement or import changed; the complete-package verification gates above remain pending and unchanged.

| Source | SHA256 |
| --- | --- |
| `JainFirst/Pairwise/NativeCylindricalRigidConcentration.lean` | `687c203437c132a3ce6c5b82bc51870ab773c731b81488d157963004fb4b57ee` |
| `JainFirst/Pairwise/NativeCylindricalRigidProfiles.lean` | `867a903f8bd3fa56b9606922e1b9eed8ae0e4e1b54c97458e8bee506f37173f1` |
| `JainFirst/Pairwise/NativeCylindricalRigidProfilesLiteral.lean` | `f4676e0ee2ad63909432942ae1b55c0df8cd1bc4bd9e694cba19fdb269f8d0ab` |
| `JainFirst/Pairwise/NativeCylindricalRigidNecks.lean` | `b20ce0c63b35a10d30a5e9e28f6efb314e07dbd06eeb4c8dfeb04d072240b6c8` |
| `JainFirst/Pairwise/NativeCylindricalRigidConvergence.lean` | `8ef6ca3bf5e770f097dbf9e17845106a82bf23034fa99d46f5711663e1806070` |
| `JainFirst/Pairwise/NativeCylindricalRigidIsolation.lean` | `db35cfe5e9fb18cf90228bdddb0400f2ce0344d366580da855ec03113f021a07` |
| `JainFirst/Pairwise/NativeCylindricalRigidFiniteness.lean` | `6b1bf8ea9b1dd9777942059ae5dec0034e1a5b0c34902170157944fe6a75aba8` |
| `JainFirst/Pairwise/NativeCylindricalRigidFinitenessLiteral.lean` | `eff0a10063895b035a9f5ac213c56da3dccda0a9c18a73c79eff945819e8bb51` |
| `JainFirst/Pairwise/NativeCylindricalRigidAligned.lean` | `96cce3e5b3cfc785abe8ec33016401f714252a2fa1050764f21e0e51330431b7` |
| `JainFirst/Pairwise/NativeCylindricalRigidIsolationAudit.lean` | `6b10d4aeb5b43ee3ef704f5beb6dc828c31daa076aa43e9451fdb0cb78766a2c` |
| `JainFirst/Pairwise/NativeCylindricalRigidAudit.lean` | `e30167169386a1f87effca8cd2a1570ff7f160172e91f968b339272222354f5a` |
