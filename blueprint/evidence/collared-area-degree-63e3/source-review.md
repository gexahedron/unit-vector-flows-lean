# Independent original-contract source review

## Scope and verdict

Action: `cylindrical-continuation-energy--equal-end-area-degree`.

Reviewed source commit: `2518c7b66d95491179174a5b5bb9c144c88e3f92` in the isolated checkout `/workspace/scratch/63e3c440b800/jain-gap`. The original action was read from `blueprint/evidence/collared-area-degree-63e3/original-action.json`, preserving its original statement and assumptions. This review covers the eight implementation modules in `JainFirst/Unconditional/ContinuationCollaredAreaDegree`, their public theorem contracts, the referenced original geometric and cap APIs, the manuscript relationship, and the updated audit/manifest source.

**PASS for mathematical original-contract coverage at source level.** The sources contain the intended full-product area/original-degree calibration and concrete applications to the original selected ordinary and translated relative continuation producers. No mathematical weakening, replacement degree, changed physical support, discarded sphere factor, endpoint substitution, or manuscript mismatch was found. The selected applications retain the existing original packet, end-member, and comparison-family inputs; they do not prove existence of those independently owned inputs.

**This is not a compilation or axiom-audit pass.** I did not compile any file, execute `Audit.lean`, modify implementation sources, or publish anything. Kernel checking, exact-source warning-as-error compilation, executed recursive axiom/origin audit, and final evidence review remain required before mathematical acceptance or blueprint promotion.

## Preserved original contract

The original statement is: “Equal-end differences of those actual collared relative classes have area 2π times their degree difference.” Its assumptions require the same full-product collared/capped classes, identical ordered endpoints, their original graph-degree difference, actual factor calibrations, and fixed trace radius. The sources meet these mathematical requirements as follows.

| Requirement | Source-level verification |
| --- | --- |
| Physical lower label | `LowerDegree` integrates on the fixed planar graph times the original time-one Hamiltonian image of the vertex brane. The whole lower coefficient cylinder is used only to read the pre-existing degree character. |
| Full upper label | `UpperArea` uses the complete selected trace times every remaining original sphere-stage factor. |
| Original graph degree | Both label calibrations end in the existing `NativeCylindricalBroken.Characters.movingEvaluation`, with the actual `chordTimeOneHomeomorph` and its homotopy. No degree is defined from area. |
| Fixed normalization | The geometric degree has coefficient `2 * Real.pi`. `Core` separately records coefficient `-(2 * Real.pi)` for the existing negative circulation exponent. |
| Actual closed difference | `ActualClasses` proves equality of the complete sewn input and output paths from the original full chord paths and endpoint clock equalities, then proves equality of labelled boundaries. |
| Retained cap comparison | Ordinary and relative capped applications use the accepted class-difference theorems on the exact retained cap records, at independently late cut indices. |
| Original selected producers | `SelectedApplication` and `SelectedRelativeApplication` explicitly name the original family data, retained datum, full chords, original packet weight, and original cap/chart constructors. |
| Relative parameter scope | Both relative necks are independently nonnegative, and both pairs of relative parameters are independent. The endpoint chart pair is chosen before all of them. Zero neck length is included. |

## Lower calibration

`lowerGraphProjectionPair` forgets only the planar graph coordinate and assembles every original dart. `lowerGraphInclusionPair` inserts the same full graph at the point over zero of the same planar graph. Their composition induces the identity on the physical lower relative homology, by the already established graph-coordinate contraction.

Relative integration naturality then identifies lower physical area with `finalVertexSupportArea` on this full-dart projection. The degree comparison uses the original common lower brane, its full-cylinder projection, and the original inverse time-one image character. The final theorem applies the existing physical final-vertex area calibration. It does not impose an area-degree premise or silently change the original lower degree normalization.

## Upper calibration and the frozen selected pair

`upperRemainingAssembly_mpullback` freezes precisely the selected pair of the existing `stageAssembly s` anchor and retains all other coordinates. Constancy of the selected pair makes its two-form pullback vanish, regardless of whether the selected edge belongs to `s`. This proves the actual form identity

\[
\omega_{\mathrm{full}}
=\operatorname{pr}_{\mathrm{trace}}^*\omega_{\mathrm{trace}}
+\operatorname{upperRemainingAssembly}^*\omega_{\mathrm{stage}}.
\]

`pairDiscArea_upper_eq_trace_add_originalStage` uses actual relative-integration additivity and naturality. It proves that both pulled-back summands vanish on the actual upper support, using its inherited smooth atlas and the actual trace/stage smooth embeddings. The identity therefore holds on every integral relative class, including classes with boundary. It does not require product-generation or replacement of `s` by `insert edge s`.

`upperRemainingPair_selected_degree_zero` proves the missing selected-edge statement about the existing `stageDegrees s`. When the edge is active, the actual diagonal pair map is constant at the chosen stage anchor. When inactive, each of the four actual pole pair maps is constant there. Each composite factors through `offDiagonalPair.snd`, so `TopPair.singularHomologyMap_eq_zero_of_fac` makes its relative homology map zero. This argument proves vanishing on all relative classes, not merely absolute ones. The active coefficient two and the four inactive pole summands match the existing `stageDegrees` definition.

`actualUpperDegrees_sum` removes exactly this proved-zero selected-stage contribution. The final upper theorem combines the original trace half-Maslov area calibration with the original full-stage physical area calibration and identifies their sum with the original `movingEvaluation`. Every remaining sphere is retained, and the same trace radius and small-radius hypothesis are used throughout.

## Closed classes, complete endpoints, and signs

`Core.pairArea_eq_two_pi_mul_originalDegree` uses simply connectedness of the actual full ambient cylinder to decompose a closed labelled class into the two genuine relative disc classes. The two label calibrations and additivity give the desired area formula on the original degree character. `pairArea_sub_eq_two_pi_mul_originalDegree_sub` states the resulting equality for two classes with the same labelled boundary.

`ActualClasses.actualCollaredClass_area_eq_originalDegree_of_endClocks` compares the actual unflattened collared squares. It uses `actualCollaredSquare_output` and `actualCollaredSquare_input` to identify the complete endpoint paths. It does not assume that those sewn paths are constant or replace them by planar coordinates or intersection points. The ambient strips and interior clocks may differ; only the full ordered endpoint chords and the endpoint clock values are required to agree.

The subtraction order is consistently first class minus second class. The degree-side sign agrees with that subtraction. The separate exponent theorem correctly accounts for `movingExponent = -movingEvaluation`.

## Selected ordinary application

`selectedContinuation_actualCollaredArea_eq_originalDegree` explicitly applies the actual-class theorem to `K.family.data c` and `K.family.data c'`, retaining the same selected family and full endpoint chords.

The capped theorem invokes `selectedContinuation_fullEndpointCapsWithGeometry_of_originalPacketWeight` once. The existential endpoint chart pair and both centered geometries precede both auxiliary parameters and both strips. Each returned original cap record is obtained once, then retained.

The only support conversion is `Eq.mp` along `upperBrane_support`, with the equality family varying only the cap record's upper-support parameter. The strip, its tracks, the chosen chart pair, and all other record parameters remain fixed. This is equality transport of the same cap record, not reconstruction with different cap maps or physical cut sequences. Sewn readbacks are proved for this exact transported record, and the generic retained-cap calibration is applied to it. The threshold may depend on the pair of strips and cap records; both cut indices are then independently arbitrary above it, as required.

## Selected translated relative application

The two named selected families, `bfirst`, and `bsecond` remain fixed inputs. Both strip types literally use

```lean
translatedData Kfirst.family Ksecond.family bfirst bsecond T c
translatedData Kfirst.family Ksecond.family bfirst bsecond T' c'
```

with their corresponding original `lowerTrack` and `compactClock`. There is no diagonal restriction `c = c'`, no equality `T = T'`, and no replacement of the two-family producer by a one-way family.

The direct actual-class theorem covers these two literal relative strips. The capped theorem invokes the accepted original-packet relative class-identification producer once, before introducing either neck, parameter pair, or solution. It retains each returned original cap record using the same upper-support-only equality transport described above. Rebuilding the sewn-readback proof does not alter any cap data; the readback is a proposition about that exact record.

The physical cuts remain `-T` and `T + 1`, or `-T'` and `T' + 1`. The two endpoint clock equalities follow from the literal `compactClock_chordStart` and `compactClock_chordFinish` lemmas. The tail equations use the accepted lemmas with hypotheses `0 ≤ T` and `0 ≤ T'`. Consequently, zero neck length is covered directly, with no hidden strictly-positive-neck hypothesis. The same original input/output chord paths are retained for both strips. The final proof applies `retainedRelativeCappedWindow_area_eq_originalDegree` with the exact transported records and independent late cut indices.

## Manuscript relationship and conditional boundary

This implements the manuscript's closed-labelled-class area argument and its application in §3.1 to the collared fixed-boundary pair. The form and degree comparisons stay attached to the original graph vertex/stage geometry and complete trace product. No manuscript correction is indicated by the reviewed material.

The area-degree action is mathematically covered at source level, conditional only on the already existing original packet/end-member/comparison-family inputs needed by its selected producers. No new area premise, arbitrary monotonicity datum, cap-existence assumption, replacement class, or index/energy shortcut has been added. The contribution does not construct the independently owned selected-family existence contract, establish a Fredholm-index theorem, or settle the separately claimed collared-Maslov action. Its direct integration proof supplies the area-degree conclusion without asserting those separate results.

## Static issues and audit packaging

The earlier upper-module missing import was corrected: `UpperArea` now directly imports `JainFirst.Unconditional.CrossBlock.Energy.LowerFactor`, which provides `mpullback_prodMk_twoForm` and `mpullback_const_twoForm'`. The reviewed source also uses `Subtype.val` and opens `Topology` where needed. No further definite signature mismatch was found in the APIs checked. This does not certify elaboration.

The latest contribution manifest contains eight implementation roots and one audit root. `Audit.lean` directly publicly imports and directly imports-all each of those eight owners. Its required table contains 28 public heads: 25 theorems and three definitions. The required-owner set equals the manifest implementation-root set, and the actual-class and both selected-family application modules are now included. These are source inventory checks only; the audit has not been executed by this reviewer.

## Reviewed source digests

All paths below are relative to the repository root.

| Module file | SHA-256 |
| --- | --- |
| `JainFirst/Unconditional/ContinuationCollaredAreaDegree/ActualClasses.lean` | `74de0b709a764565f8bda9721ba50027b9f43cc8b1d336ab3fe5ce9240cf4239` |
| `JainFirst/Unconditional/ContinuationCollaredAreaDegree/Core.lean` | `3e920b311324bd507f4668b65176e7d18163fb2b027f13b75671f2cc7b2bd837` |
| `JainFirst/Unconditional/ContinuationCollaredAreaDegree/LowerDegree.lean` | `21e0132fc54ad5e64a37dd228c56dcbe4c69334bfee02c13edec48f00ef8607b` |
| `JainFirst/Unconditional/ContinuationCollaredAreaDegree/SelectedApplication.lean` | `f964c89d8498be0244a85f7f7700f48b9003918aacfc92e94bdddb1a8416c55d` |
| `JainFirst/Unconditional/ContinuationCollaredAreaDegree/SelectedRelativeApplication.lean` | `f34c7406632dcb32f63a226aeec497b8cc5e09ebb9ee73b1362ac4c4f603915f` |
| `JainFirst/Unconditional/ContinuationCollaredAreaDegree/UpperArea.lean` | `6259c7fe81bec6bd1e890f4b333e9bc688970b69fa72b5d5507eae5ecb12c5ff` |
| `JainFirst/Unconditional/ContinuationCollaredAreaDegree/UpperDegree.lean` | `91ee4bd8c75cd23d91e3e1270c82bc1316a80036a659f057fe86cf2159b56551` |
| `JainFirst/Unconditional/ContinuationCollaredAreaDegree/UpperFrozenDegree.lean` | `1a940cd17673bbd64f1fd3bcb9a63590826bc4ffad49dd3d956a464db1ae6fd7` |
| `JainFirst/Unconditional/ContinuationCollaredAreaDegree/Audit.lean` | `0a870c01ab25d197276392cf30ec2cafd0ce5047ab794fadc324a0a23aef41d6` |

## Published proof-fix addendum

Reviewed published update: `c1c0b2a5ab8d71e3eb531fc3ac216ae3082b969e`, compared with `508317482d3c53fca16e24ca534b28efa31eae28` through the GitHub connector while the execution host was offline. The comparison contains one commit modifying exactly five implementation files. All nine implementation/audit source files were fetched at the published base commit, and their independently computed UTF-8 SHA-256 digests all matched the nine digests above. The original local `2518c7b66d95491179174a5b5bb9c144c88e3f92` review is therefore bound to the published `5083174` source by file contents. The exact commit diff and complete contents of all five changed files at `c1c0b2a` were then reviewed.

**PASS: the published changes preserve the mathematical contracts and proof strategy reviewed above.** No theorem hypotheses, conclusions, subtraction signs, degree normalizations, physical supports, original producer data, or parameter quantifiers have been weakened or replaced.

| File | Exact change and review |
| --- | --- |
| `ActualClasses.lean` | Opens `ContinuationCollaredClass` to resolve the intended `CenteredBoundaryGeometry` name. |
| `SelectedApplication.lean` | Parenthesizes the `WB` notation before `.H`, `.C`, and `.outgoingProfile`, ensuring field access on the already intended buffered-window expression. |
| `SelectedRelativeApplication.lean` | Opens `ContinuationCollaredClass`, removes the broad `CrossBlock` opening, and fully qualifies the same `CrossBlock.pairArea`. This resolves brane-name ambiguity without changing physical area or any producer, cap, clock, endpoint, or quantifier. |
| `UpperArea.lean` | Replaces two reverse composition rewrites with explicit pointwise relative-homology composition equalities derived from the same existing pair-map equalities `hm`. |
| `UpperFrozenDegree.lean` | Removes terminal `rfl` tactics after `simp only`, leaving the same selected-pair constancy goals and factor-through-subspace argument. |

In both changed `UpperArea` branches, applying relative homology to `hm` and evaluating at `B` proves that the smooth support-map homology applied after the identity relabelling equals the original trace projection or original remaining-stage reader on `B`. Rewriting this equality inside the same relative-integration naturality equation proves exactly the intended original pairing identity. No alternative class or map is introduced.

The four unchanged files retain the digests above. The five updated digests at `c1c0b2a` are:

| Module file | SHA-256 |
| --- | --- |
| `JainFirst/Unconditional/ContinuationCollaredAreaDegree/ActualClasses.lean` | `471ebc35031ef769e4148a485b9185c875a4b8dc52014378875c5ea83256b6fc` |
| `JainFirst/Unconditional/ContinuationCollaredAreaDegree/SelectedApplication.lean` | `936b9a972261279f17628ed34a3035e960512cad86f51a07bba4e9c363a301bd` |
| `JainFirst/Unconditional/ContinuationCollaredAreaDegree/SelectedRelativeApplication.lean` | `f8adc1340ababe1ef8cf8963ea6a36c6a2899d2784eecc5321aa416dc51f2927` |
| `JainFirst/Unconditional/ContinuationCollaredAreaDegree/UpperArea.lean` | `9598c306b6a3a6ba0a2403d3002b648aadf89b17e8fdced4b9fd9f396b944962` |
| `JainFirst/Unconditional/ContinuationCollaredAreaDegree/UpperFrozenDegree.lean` | `c017350d4f293206a3f184b5436a332666b81e76cef1012979d628428ce2408a` |

This addendum certifies source fidelity and mathematical contract coverage, not successful Lean elaboration or execution of the exhaustive axiom audit. It does not cover subsequent uncommitted changes. Exact-source compiler, audit, and evidence checks remain required before promotion.

## Status and dependency recommendation upon acceptance

Use `status: "conditional"` and copy the class-identification action's existing `conditionalOn` verbatim. This was verified on main in `blueprint/milestones.json` blob `79a2748eeb093b08a469c9e4240545eb7e07e00a`:

```json
"conditionalOn": [
  {
    "node": "cylindrical-continuation-energy--fixed-boundary-collar",
    "hypothesis": "The original selected-data application of the fixed-boundary-collar action: the required retained continuation members and relative homotopy tracks are represented by the same one-way family and the literal translatedData Kfirst.family Ksecond.family bfirst bsecond T c family for every nonnegative T, retaining the original datum, packet weight, full chord paths, boundary labels and both selected base parameters."
  }
]
```

The generic geometric area-degree theorem requires no area-degree premise. The selected applications nevertheless take the existing comparison families and original packet inputs; they do not prove that independently prescribed original selected objects have that family representation. This is precisely the inherited condition above, without an additional mathematical condition introduced here.

Pruning **only** `cylindrical-continuation-energy--collared-maslov` from this action's `needs` array is justified upon acceptance. The reviewed proof uses physical lower integration, physical upper integration, the existing trace half-Maslov area theorem, and the original vertex/stage degree calibrations. It does not use identification of the whole actual collared class's Maslov index, which is the separate collared-Maslov action. The trace half-Maslov calibration remains distinct from that unused global collared-class identification.

Retain all other existing dependencies, the original action statement and assumptions, the separate Maslov node, and the frozen layout positions. The evidence should explicitly state: “The area-degree identity is proved directly from physical relative integration on both actual labels and their existing original degree calibrations. The whole collared-Maslov identification is not used by this proof.” No metadata was edited by this reviewer.

## Subsequent Core tactic adjustment

After the host recovered, I inspected the exact local diff of `Core.lean` against `c1c0b2a5ab8d71e3eb531fc3ac216ae3082b969e`. Its sole change replaces

```lean
rw [hdegree, Int.cast_sum, Finset.mul_sum]
```

with

```lean
simp only [hdegree, Int.cast_sum, Finset.mul_sum]
```

in the final finite-sum calculation of `pairArea_eq_two_pi_mul_originalDegree`. This repeatedly applies the same degree equality, cast-of-finite-sum equality, and multiplication distribution to the nested sums. The theorem statement and all preceding geometric arguments remain unchanged. **PASS for mathematical source fidelity of this exact adjustment.** The reviewed adjusted `Core.lean` SHA-256 is `074cea5caab3e272dc21367941db48a9ff2652b6fa3397c2e92aa1f07981c148`. At the time of this read it was an uncommitted change; a future commit can be bound to this review by that digest. No Lean compilation was performed by this reviewer.

## Scoped evidence verifier: static review only

I independently read `tools/lean/collared_area_degree_verify_63e3.py`, the scoped evidence packager and workflow, and the unchanged common `tools/lean/ci.py` and `tools/lean/lean_gate.py`. The reviewed verifier SHA-256 is `511f28bd80f29e6da2e6af3b258787bac24dd422b04aed559df9ce5d9856fe8f`.

**PASS for static consistency with the current hosted build recipe.** The verifier checks the archive's complete inventory and bytes, source/configuration files against the exact Git commit, the exact two-parent integration and its base, nine fresh root receipts, the real compiler identity and flags, the ABI-specific worker gate and its unchanged source hash, all emitted owned outputs against both receipts and packaged bytes, the four mandatory Lean companions, and any additional emitted companions. It checks direct owned imports against freshly produced outputs and cross-links imported borrowed artifacts in the fresh namespace to the inherited inventory. The borrowed inventory excludes all owned module stems. It checks the 28 public heads, eight implementation origins, dynamic declaration/visibility counts, and recursive Std3 axiom unions against the exhaustive audit transcript.

The initial static gaps were addressed before this verdict: the verifier source is packaged and compared with the running verifier, incremental/fresh-driver logs are required, the worker gate is bound to the unchanged common gate source, borrowed receipts are cross-linked, and verifier-only changes are included in the workflow trigger. Successful verification writes a separate `verification.json`; failed-build or failed-verification artifacts remain available without being labelled accepted. Neither common build gate was changed.

This check intentionally does not rehash omitted external dependency bytes or prove that receipt contents are authentic independently of the hosted run. Its output correctly limits itself to byte and receipt/audit consistency and retains independent original-contract review as a separate requirement. No current evidence archive was available during this review; I did not execute the verifier, run Lean, or grant an artifact-verification pass. Further optional verifier work is paused until an actual archive is available.

## First compiler-diagnostic repairs: upper modules

I reviewed the uncommitted upper-module diff against `a0a51049bd3f368efd1567940d4c76704a4303a2` and the relevant saved hosted/local diagnostics. **PASS for original-statement and manuscript fidelity of these exact repairs.**

`UpperArea` now uses `SmoothForm.coe_mpullback` to expose the rough forms of the same smooth pullbacks. The explicit `hi` type and pullback source models retain the original upper pair-label atlas. `ha_val.symm` and `hb_val.symm` have the required naturality orientation. The form sum is still the actual full-product form, and explicit unfolding of `pairDiscArea`/`pairLabelRelativeArea` still identifies the same physical relative integration. `UpperDegree` changes `rw` to `erw` for the intended definitional identifications; the existing degree and positive `2π` normalization are unchanged.

`UpperFrozenDegree` qualifies categorical zero composition, replaces deprecated conditional rewrite names, and unfolds the existing local `anchor` in the two constant-coordinate goals. That anchor remains exactly the original `stageAssembly s` point used by `upperRemainingAssembly`. No new stage, selected point, graph degree, sign, radius, chart, endpoint, or theorem premise is introduced. The zero-degree proof still applies to every relative class.

| Reviewed module | SHA-256 |
| --- | --- |
| `UpperArea.lean` | `1c6fae22784b6ec577cd1ab9c77700b220b3ec13b1b3dba2693c75d6c6c911c5` |
| `UpperFrozenDegree.lean` | `ddc54a681be76c95ff8fe965591ee0a18665651c8a6d1f994563121a79932903` |
| `UpperDegree.lean` | `8a10d27c0e229784c9c432e1cd5c73620e62142ce8983015e818328ffc8254eb` |

The saved first hosted build and the saved pre-anchor local diagnostic failed; they are diagnostic evidence, not acceptance evidence. This review does not certify a later compiler result. Fresh owned-root outputs, exhaustive audit, and archive verification remain required. Lower-module repairs were still pending at this read and will require their own source review.

## First compiler-diagnostic repairs: lower module

I subsequently reviewed the exact `LowerDegree.lean` diff against `a0a51049bd3f368efd1567940d4c76704a4303a2`. **PASS for mathematical fidelity to the original action and manuscript.** The reviewed SHA-256 is `b9538c61212e3286d1c0575013e7dd8247e111dd810ebd26d0311bafed7afddc`.

Two helper binder corrections are explicit: `include hprofile` retains the already intended smooth-profile input used to obtain continuity in `lowerGraphProjection_inclusion_homology`; `omit [Fintype V]` removes an unused finiteness input from the elementary support-membership lemma. The contraction helper's continuity requirement is now correctly represented in its Lean interface. This adds no assumption to the final area-degree theorem, which already carries that same smooth-profile hypothesis.

Parenthesizing `(Form).val` selects the intended physical product form. The `SmoothForm.coe_mpullback` bridge proves the rough-form version of the same original coordinate symplectic identity. The two `rw` to `erw` changes permit the intended definitional identifications between the physical labels and the existing moving-character labels. The actual lower support, complete original dart projection, inverse time-one graph character, integration pairing, and positive `2π` degree normalization are unchanged. No coefficient-cylinder area, replacement class, or new degree is introduced. I did not edit implementation or run Lean; the four repaired modules still require fresh compilation and exhaustive audit before acceptance.

## Direct conditional-input arrow and final review bindings

At source checkpoint `4a3ccb651065d39c2116f6577817efec6ba9548a`, I independently checked `validate_action_inputs`, `reviewed_action_digest`, `validate_source_review`, and the frozen graph checks in `blueprint/build.py`. The validator requires every `conditionalOn` target to occur directly in the action's `needs`, even when it is already an ancestor. This refines the earlier dependency recommendation: upon successful acceptance, remove the unused `cylindrical-continuation-energy--collared-maslov` input **and add** the direct `cylindrical-continuation-energy--fixed-boundary-collar` input. Retain the other five original inputs. The resulting six inputs are:

```json
[
  "cylindrical-continuation-energy--class-identification",
  "cylindrical-continuation-energy--fixed-boundary-collar",
  "trace-maslov",
  "degree-energy-bound--compact-stage-class-area",
  "degree-energy-bound--vertex-maslov-degree",
  "degree-energy-bound--stage-maslov-degree"
]
```

**PASS for mathematical fidelity of this exact proposed prerequisite adjustment.** The added direct arrow records the identical inherited original-family representation condition quoted above; it introduces no additional condition, changes no selected witness, and proves no previously missing family constructor. The original action statement and assumptions remain verbatim. The status must remain Conditional on that exact condition after successful acceptance. The direct area proof still uses the actual trace calibration without depending on the separate whole-collared-class Maslov identification. The separate Maslov node remains untouched.

The structural and visual records must reflect precisely these removed/new arrows. `fixed_graph` checks the frozen structure and exact edge inventory, so updating only the live `needs` array would be inconsistent. Preserve all node geometry and `layout_areas.json`; do not rerun layout as part of this adjustment. In the reviewed frozen layout, the new prerequisite already lies above the result (`cy = -3085.47` and `-2652.46`, respectively). An eventual publication still needs an exact before/after comparison of every node's geometry and all unaffected edges. This reviewer has not edited any active metadata or frozen files.

For `evidence/complete-source-audit.json`, update only the affected `activeContracts` entry and related current source fingerprints. Its `nodeSha256` must be computed with `reviewed_action_digest` on the **final entire node**, after setting status, files, evidence, `needs`, and the copied `conditionalOn`. That digest excludes only the generated `sources`, `mathReferences`, `mathContext`, and `mathReferenceNote` fields; it includes the statement, assumptions, all evidence prose, and input contract. `reviewBasis` should cite this original-contract review and the eventual executable/certificate review records. `sourceChecks` should identify the actual lower and upper area calibrations, selected-pair original-degree vanishing, full-class difference theorem, and both selected ordinary/relative consumers, with their real declarations, current lines, and material hypotheses. In particular, retain the original-family representation premise, full ordered end paths and endpoint clocks, fixed trace radius, original packet/caps, and independent nonnegative relative necks including zero in those descriptions.

The receipt's `sourceSha256` must cover every final `node.files` path and every `sourceChecks.path`. Bind all eight implementation roots and `Audit.lean` to their exact reviewed bytes, and bind the published review separately by its final file hash rather than a self-referential hash within this report. All nine implementation/audit digests at the checkpoint above match the latest corresponding digests already recorded in this review. The verbatim `original-action.json` SHA-256 is `58e5da834c7e1c45b6db66bc56900f346bff73ec8fc619b9eb742b69b63b9a52`; the reviewed `blueprint/build.py` SHA-256 is `fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3`.

Keep source review distinct from final execution evidence. Final acceptance must also bind the exact checked integration commit, PR head and actual base, run/attempt, archive SHA-256, verifier SHA-256 and result, nine fresh root receipts, and exhaustive eight-origin/28-public-head audit. Do not equate this local source checkpoint with the hosted checked commit without verifying matching source hashes. The atomic catalogue must mirror the final live node, as the existing preservation validator requires. No successful fresh build, exhaustive audit, archive-verification pass, or blueprint promotion is certified by this metadata review.

## The separate Maslov action remains relevant to actual index attachment

I reviewed the fresh main action records at `397705d` and PR123 at head `a549e8f2c32284b764b2d215a8ae4e3f42ffc31a`, including its `NativeSections`, `ClosedDifference`, `GeometricMaslov`, expanded `Consumer`, contract and independent source review. The dependency-pruning recommendation above must be combined with a review of the chosen index route: the area action is currently the Maslov action's only consumer, but the Maslov construction has a genuine independent use in the actual-index attachment.

**Recommended mathematical route:** remove the unused Maslov-to-area arrow and, after coordination with the owners of the index and Maslov actions, record `cylindrical-continuation-energy--collared-maslov` as an input of `cylindrical-comparison--actual-index-attachment`. Do not preserve an unused area arrow for reachability, and do not infer that the Maslov action is obsolete solely from the direct area proof.

The source-level interface is concrete. The existing theorem `JainFirst.Pairwise.exists_originalCollaredFixedLabelRelativeLoop` in `ContinuationActualIndex/RelativeActualCollaredTraceLoop.lean` explicitly takes a full-product `MixedStageCobordismRelativeSections` value `C` and its two native embedded-tangent readbacks. It identifies `C.maslov` of the literal closed signed square difference with the measured trace-loop degree. PR123's `originalCollaredNativeSections` and its `_lower`/`_upper` theorems construct precisely this geometric kind of data on the original lower height-flow brane and full upper trace product. Its extension-independence theorem and expanded consumer ensure that an analytically constructed section with those same tangent readbacks gives the same geometric character. Its closed-difference and cap consumers identify that character's argument with the original collared/sewn/capped class difference. This is a real mathematical interface, not an arrow invented to retain a node.

The manuscript after `eq:planar-collar-area` uses exactly the relative identity `ind D_u - ind D_v = mu([collared u] - [collared v])`. The downstream fixed-index energy and chain-index nodes also need this geometric index attachment independently of the direct area-degree proof. The actual-index action remains responsible for the original fixed-parameter state operator, retained weight, the analytic gauge/frame comparison, and the identification of any inverse-gauged centre with the same original collared class. PR123 does not prove these analytic obligations, and neither a new dependency nor its source review closes them.

One precision point belongs to the index owner: PR123 and the manuscript attach the intrinsic Maslov character to a **closed difference**, not an absolute integer to one open polygon class. An individual-operator index statement must retain a reference class or the appropriate endpoint normalization; otherwise it should be read and formalized as the displayed relative-index formula. This is not a manuscript defect and does not affect the area contribution's reviewed equal-end contract.

A read-only graph calculation using the retrieved main records confirmed that removing only the area arrow makes exactly the Maslov node unreachable; adding the mathematically justified index-consumer arrow restores all 791 ancestors of `target` without a cycle. The Maslov node and index node lie in distinct frozen panels (`edge-energy` and `edge-comparison`), so this new cross-panel arrow does not violate the within-panel top-to-bottom rule while retaining their positions. Its eventual geometry, updated index-node source-review binding, and exact before/after preservation checks still need publication review. No active metadata, source implementation, or other agent's claim was edited by this reviewer.

## Final preferred conditional representation: immediate class-identification input

The agreed recommendation for eventual publication is to use the **immediate class-identification input** as the carrier of the unchanged inherited hypothesis. This supersedes the earlier recommendation to add a direct fixed-boundary-collar arrow. It matches the representation independently reviewed in PR123 and requires no redundant new area-node prerequisite.

```json
"conditionalOn": [
  {
    "node": "cylindrical-continuation-energy--class-identification",
    "hypothesis": "The original selected-data application of the fixed-boundary-collar action: the required retained continuation members and relative homotopy tracks are represented by the same one-way family and the literal translatedData Kfirst.family Ksecond.family bfirst bsecond T c family for every nonnegative T, retaining the original datum, packet weight, full chord paths, boundary labels and both selected base parameters."
  }
]
```

**PASS for this exact representation.** Only the immediate carrier-node identifier differs from class identification's own condition. The hypothesis text is copied verbatim, so the mathematical prerequisite, original selected objects, and all quantifiers are unchanged. Class identification is already an immediate input and remains Conditional on that exact fixed-boundary-collar premise. This records the inherited condition through the theorem actually consumed, without asserting that the class-identification theorem or its selected-family application is unconditional.

The area node's preferred five `needs` entries are its original `class-identification`, `trace-maslov`, `degree-energy-bound--compact-stage-class-area`, `degree-energy-bound--vertex-maslov-degree`, and `degree-energy-bound--stage-maslov-degree` inputs. Remove its unused collared-Maslov input; do not add a direct fixed-boundary-collar input. Retain the separately reviewed, owner-coordinated Maslov-to-actual-index arrow. The original area statement and assumptions remain verbatim, with eventual status Conditional only after successful final acceptance.

I independently executed the unchanged `validate_action_inputs` on an in-memory copy of the metadata containing precisely this condition, the five area inputs, and the reviewed Maslov-to-index input. It passed. The same check confirmed byte-identical hypothesis text, unchanged area statement and assumptions, a Conditional immediate carrier, and the fixed-boundary-collar action retained as that carrier's ancestor. This checks the input schema only, not the full publication build or mathematical/executable acceptance. No metadata or proof files were written. Final source-review bindings must be computed from this preferred representation; the earlier six-input candidate must not be used for the final node digest.

## Second compiler-diagnostic repairs: exact original maps and area functionals

I independently reviewed the current `LowerDegree`, `UpperArea`, and `UpperDegree` diffs against `4a3ccb651065d39c2116f6577817efec6ba9548a`, including the final `UpperArea` change to the canonical `relativeArea` target followed by `simpa only [← hForm] using hadd`. I compared the instantiated character readbacks with their original declarations and the area target with `pairDiscArea`, `pairLabelRelativeArea`, `relativeArea`, and `relativeArea_add`.

**PASS for mathematical fidelity of these exact source repairs.** The final area-degree statements, physical supports, original data and graph degrees, actual class arguments, fixed trace radius, and positive `2π` convention are unchanged.

`LowerDegree` moves the `omit`/`include` wrappers before the documentation comments, removes the genuinely unused `Fintype V` helper input, unfolds the existing `lowerFactorForm`/`compactForm` product aliases, and explicitly reduces identity application in the homology contraction. Its typed `hdisc` is the pre-existing `movingEvaluation_disc` at the original time-one Hamiltonian homeomorphism, original homotopy, original profile, lower label, and same `B`. The locally named `inclusion` is exactly the original identity label-pair map; the subsequent assembly and image-cylinder projection still compose to the physical full-dart lower projection. Explicit arguments in the final calibration rewrite instantiate the same existing theorem. Apart from removing that unused helper instance, no mathematical hypothesis or conclusion changes.

`UpperArea` applies each already derived homology-map equality through the corresponding actual trace or stage area functional, then composes it with the naturality equality in the required orientation. The final `change` unfolds the existing physical upper-label area using its same native atlas, unchanged full form and relabelled class `B₁`. Rewriting the form sum in `hadd` changes only its definitional presentation and dependent proof arguments. Both original factors remain present, and no integration functional or class is replaced.

`UpperDegree` instantiates `movingEvaluation_upper_disc` explicitly at the same original graph data and `B`, obtaining the pre-existing `actualUpperDegrees`. It then uses the same trace/stage calibrations and selected-pair zero-degree result. The typed equality prevents broad unification through the homology implementation; it introduces no new degree or premise.

| Reviewed module | SHA-256 |
| --- | --- |
| `LowerDegree.lean` | `5aba1d47c115d6026186964f0534cd1a29ec4f151fe289e6605f080cde86a8c6` |
| `UpperArea.lean` | `c1d588576fce8809b89b8bda28b64181830504148d7c6489200e7cf80fa384b9` |
| `UpperDegree.lean` | `8892f72b75fe6358e99721368b073590be5a1089a55a8b71a9a6a52e5b2a056e` |

`UpperFrozenDegree.lean` remains byte-identical to the previously reviewed digest `ddc54a681be76c95ff8fe965591ee0a18665651c8a6d1f994563121a79932903`. This addendum is a source-fidelity review, not independent verification of any hosted or local compilation result. I made no implementation edits and ran no Lean process. The repaired roots, complete fresh build, exhaustive audit, and final archive acceptance remain separately required.

## Lower character evaluation: final explicit congruence repair

I reviewed the sole implementation diff against `e8aae7bc404bfc16d28822fade5af48b49e32664`: the final `rw [he]` in `movingEvaluation_lower_disc_eq_original` is replaced by `congrArg` applying the original inverse time-one pair-map homology and then `GraphCoefficients.vertexDegrees G φ` to the same equality `he`. **PASS for mathematical fidelity.** The direction of `he` is unchanged, and the explicit evaluator is exactly the one exposed by the preceding original lower-brane and final-vertex readbacks. No theorem type, class, map, selected datum, degree, or sign changes. The reviewed `LowerDegree.lean` SHA-256 is `2762a19f140be423b9508f1c382dec807e1760d4167e041a885f562596f17dcd`. No Lean execution or fresh-build/audit acceptance is certified by this source-only review.

## Lower coefficient helper: unused-instance omission

I checked the exact diff against `8159384549539fa6c90fc08ba5ecc246c482e47d`: the sole change is `omit [Fintype V] in` immediately before `movingEvaluation_lower_disc_eq_original`. **PASS for source fidelity.** This only removes the unused vertex-finiteness instance from that coefficient-readback helper; its formula and proof are unchanged. The final physical lower area theorem and all original object, degree, and sign contracts are unchanged. The reviewed `LowerDegree.lean` SHA-256 is `45536ed7290b4c2aec8a8a7f437552ba667ea03ce5c4f5a387e3403bda8e5f0d`. This is independent exact-source review, not a compilation or full-audit acceptance.

## Core same-boundary theorem: explicit ambient arguments

I reviewed the sole `Core.lean` diff against `e6e746ec60ed17cdd21a13553582f7020646308b`. It explicitly supplies `(X := TopCat.of Target)` to both boundary maps in `hboundary` and to the boundary map in `hc`. **PASS for mathematical fidelity.** This is the identical full ambient already fixed by the types of `A`, `B`, and `Labels`; it changes no hypothesis, class, subtraction sign, or conclusion. The closed-class proof, all calibration proofs, and compiler resource limits remain unchanged. The reviewed SHA-256 is `7d63e07b6f5ee4a3e51b13a4efe5634c0ff4f1f072aeb191e4edaee27e0c373e`. No Lean execution or fresh-build/audit acceptance is certified by this source-only review.

## Actual collared boundary equality: explicit ambient arguments

I checked the exact `ActualClasses.lean` diff against `84c934f861f262828167520be1db04b1ba96bbbc`. Its only changes supply `(X := TopCat.of Target)` to the two boundary maps in `hBoundary`. **PASS for mathematical fidelity.** Both maps already concern the same original full-product `actualCollaredClass` values and labels; all theorem statements, complete endpoint-path comparisons, cap records, late-cut class rewrites, and signs remain unchanged. The reviewed SHA-256 is `9e06e61d68724bb50c6e7946a78f65aa0dec8b4e561044a0d10405388f455d32`. The three public declaration line numbers remain 89, 139, and 183. This is source-only review; no compilation, exhaustive audit, or artifact acceptance is claimed.

## Actual class and retained-cap identities: explicit equality transport

I reviewed the stable `ActualClasses.lean` diff against published head `84c934f861f262828167520be1db04b1ba96bbbc`, including the preceding explicit ambient annotations. **PASS for mathematical fidelity.** All three textual theorem signatures are unchanged. The local `B` is literally the same first actual collared class minus the same second actual collared class; its explicitly typed `hClosed` uses the unchanged full-end boundary equality and `map_sub`. The explicit kernel subtype supplies that identical closed class to the existing physical area/original-degree theorem.

Both retained-cap applications now transport the same proposition `area A = 2π * sum (ev A)` with `Eq.mpr (congrArg ... (hN j hj k hk))`. I checked the accepted ordinary and relative class-comparison signatures: each `hN` states **the original retained capped difference equals the original actual collared difference**, so the transport has the correct direction. The supplied actual-class theorem and every cap, sewn-readback, geometry, endpoint, clock, and late-cut argument are unchanged. The repair changes neither degree semantics nor subtraction sign, support, cap witnesses, thresholds, or quantifiers.

The reviewed source SHA-256 is `aeeb3da4d3debe43a7686b8e07854cb5d2c539d6603d61fe650139851f98c4e3`. The three public declaration lines are now 89, 145, and 190. This is an exact-source fidelity review only; the working-tree repair is not asserted published, compiled, audited, or accepted. No Lean process or implementation edit was performed by this referee.

## Actual conclusion maps: explicit original labels, profile, and domain

I reviewed the final stable `ActualClasses.lean` diff against published head `84c934f861f262828167520be1db04b1ba96bbbc`, including the preceding faithful class and cap-equality transports. **PASS for mathematical fidelity.** The new `area` notation fixes `L₀` to the same actual lower graph over the original time-one moved vertex support, `L₁` to the same original upper support, and `profile` to `W.outgoingProfile` in the same lower embedding, range, and Lagrangian proof. I checked the defining sources: `W.outgoingProfile` unfolds to `cylindricalTestProfile W.H (W.C + 1)`, exactly the smoothness proof already denoted `hW`.

The type ascriptions expose the existing maps `pairArea ... : PolygonClass (TopCat.of Target) Labels →ₗ[ℤ] ℝ` and `movingEvaluation ... : PolygonClass (TopCat.of Target) Labels →ₗ[ℤ] (E → ℤ)`. The original `movingLabels` reduce to these `Labels` because `chordTimeOneHomeomorph` has underlying map `chordFlow P 0 1`, the same map defining `chordFinalLower`. Thus these are the original physical area and graph-degree maps on their existing canonical domain. No new map, relabeling, class transport, normalization, support, or assumption is introduced by these annotations.

All three textual theorem signatures remain unchanged, and the earlier explicitly reviewed `B`, boundary-zero witness, and retained-cap equality transports are retained. The stable source SHA-256 is `c1a77853a061cfb3a701813b1e93292d3933ba70665669336d74d669a927e06b`; the public declaration lines are 94, 150, and 195. This addendum certifies source fidelity only, not publication, compilation, exhaustive audit, or final action acceptance. No Lean execution, implementation edit, or common-gate change was performed by this referee.

## Stable three-consumer batch: selected original maps

I independently reviewed the corresponding notation-only repairs in `SelectedApplication.lean` and `SelectedRelativeApplication.lean` against published head `84c934f861f262828167520be1db04b1ba96bbbc`. **PASS for mathematical fidelity of the whole three-consumer batch.** Each selected module adds its existing physical `Labels`, explicitly supplies `(WB).outgoingProfile` and the same lower/upper supports to the original `pairArea`, and ascribes the original area and `movingEvaluation` maps to their canonical full-product labelled-class domains. I checked `originalMovedLower` in `NativeCylindricalGraphSelectedHeight.lean`: by definition it is `chordFinalLower (originalHeightData ... (∅, false)) G.vertexConstraint`, exactly the source expression denoted `P₀` in both selected modules. No alternative datum, support, height flow, degree character, map, or relabeling is introduced.

The entire theorem section of each selected module, including both theorem statements and proof bodies, is byte-identical to published84. Hence the original selected-family/packet inputs, common-chart quantifier order, original cap producers and support-proof transport, complete ends, independent relative necks including zero, independent parameter pairs, and late cuts are unchanged. The earlier reviewed `ActualClasses` repair remains the same stable `c1a77853…` source. The three-file review binds these exact bytes:

| Module | SHA-256 | Public declaration lines |
| --- | --- | --- |
| `ActualClasses.lean` | `c1a77853a061cfb3a701813b1e93292d3933ba70665669336d74d669a927e06b` | 94, 150, 195 |
| `SelectedApplication.lean` | `17e7830155cfce26d88ae861d64676d6b0484add309047d00134bc79420dccc0` | 88, 120 |
| `SelectedRelativeApplication.lean` | `a3220f93771bffc977661397b1dc43ceb86d34cb59c535d16077129c230a4018` | 98, 135 |

This is a pending exact-source fidelity checkpoint. Publication, a successful exact-source fresh build, the complete actual audit transcript, and original-artifact acceptance are still separate requirements. No implementation, active blueprint metadata, paper, build gate, or compiler limit was edited by this referee, and no Lean process was run.

## Actual continuation variables: literal types prevent captured-notation replay errors

I independently reviewed the `ActualClasses.lean` diff against published diagnostic head `c8ab4d3a23a2155e771e322514ae6a4988423b11`. **PASS for mathematical fidelity.** Only the three later `variable` blocks in `Original`, `OrdinaryCaps`, and `RelativeCaps` change. Each expands the local notations `RD`, `Target`, `LowerFibre`, `Upper`, and, in the cap-chart types, `IA`, to the exact expressions in their existing notation declarations. The remainder of each section, including all three theorem statements and proof bodies, is byte-identical to that published head. The full-product continuation datum, physical lower graph, original upper support, complete ordered end maps, cap witnesses, clock arguments, charts, degree character, and positive `2π` convention are unchanged. This restores the intended variable types without adding a mathematical premise, class transport, or alternate construction.

The repair addresses a concrete elaboration-context failure. In the original native `c8ab` diagnostic, the directly written graph, edge, datum, stage, window, and clock variables are clean before the class application. The notation-captured occurrences instead contain synthetic placeholders: `RemainingDart sorry`, `compactSupport sorry (chordFinalLower sorry sorry)`, and `remainingStage sorry sorry`. The no-recovery wrapper subsequently exposes an application mismatch at the original `hUpper`. The diagnostic log reviewed here has SHA-256 `20c95b45b60a8405175eaaa7a6b4fe84de3809f39800ba8f8e48f7e732419ac8`.

The pinned Lean `v4.36.0` sources explain this pattern. [`Notation.elabNotation`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Notation.lean) allows section-variable capture in local notation; [`Quotation.quoteSyntax`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Quotation.lean) records the variables' unique names in quotation resolutions. [`Term.resolveName`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Term/TermElabM.lean) recovers those captured variables through `sectionFVars`. However, [`Command.runTermElabM`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Command.lean) replays stored variable binders before filling that map and then clears the replay diagnostics. This accounts for the otherwise hidden malformed local types; the later whole-body recovery does not show that the imported original class has an axiom gap. Expanding only the affected variable declarations removes the capture dependency. The unchanged-budget diagnostic is still required to confirm the repaired elaboration, and this source review does not assert it has already succeeded.

The reviewed `ActualClasses.lean` SHA-256 is `0b4470a63e3506bf60b762f66da1a02d98f9563835a114b61c6058ba3c5ecdc2`. Its public declaration lines are now 99, 163, and 216. The other eight owned Lean files, including the five previously validated geometric/Core roots and both selected consumers, remain byte-identical to the prior reviewed profile. I also verified that the normal scoped workflow differs from the reviewed `0645b38435683684e59865e3c4e23cd7fac1726b` version only by `cancel-in-progress: false` becoming `true`; the new workflow SHA-256 is `f546f25a6a7af37439a08a9892127e71019ecdb49f9f1dfe1a94e99729d1aaa2`. Normal roots, flags, gates, cache handling, and evidence steps are unchanged.

This addendum approves exact source fidelity only. The pending source profile changes only the ActualClasses source hash and that previously reviewed scheduling-only workflow hash. Publication, all nine fresh-root checks, the exhaustive actual axiom/type/origin transcript, and original-artifact acceptance remain required. No proof implementation, live blueprint metadata, manuscript, common gate, or compiler limit was edited by this reviewer, and no Lean process was run.

## Selected profile notation: original window functions stated explicitly

I independently reviewed the exact `SelectedApplication.lean` and `SelectedRelativeApplication.lean` diffs against published source `ac2ecf3ee2a99d359cd72c5ac14a4b3a5583d3da`. **PASS for mathematical fidelity.** Only the existing `Labels`, `hW`, `area`, and `ev` local notations change: parenthesized window dot notation becomes the original fully qualified `NativeCylindricalTestWindow.outgoingProfile`, `H`, and `C` applied to the same `WB`. In both files `WB` remains exactly `NativeCylindricalAdmissible.bufferedWindow W`. I checked the original window and buffer definitions in `NativeCylindricalTestConfiguration.lean` and `NativeCylindricalAdmissibleVisits.lean`; these applications select the same profile, height, and margin. In particular the smoothness witness still uses that profile's height and its own `C + 1`.

The canonical labels, original moved lower support and height datum, original upper support, physical `pairArea`, original `movingEvaluation`, and their domain ascriptions remain identical. This is a quotation-precheck syntax repair, not a new support, map, class, degree, assumption, normalization, or relabeling. Quotation prechecking remains enabled. The entire theorem section of each file, including both theorem signatures and proof bodies, is byte-identical to the published source. Thus the original selected families and packet inputs, exact retained cap producers, equality transport of the same upper support, full ordered ends, common charts chosen before the parameters, independent nonnegative relative necks including zero, independent parameter pairs, and late cuts are preserved.

| Module | SHA-256 | Public declaration lines |
| --- | --- | --- |
| `SelectedApplication.lean` | `70b84665be426d739f6b5a7bea945c0783602f53cf4e6de93d2e75a045e46fea` | 92, 124 |
| `SelectedRelativeApplication.lean` | `581f72498339d080188b448102da06c5bbb7fad2a16d817c2a2e6d2892942e04` | 103, 140 |

The new pending 18-source profile changes only those two owned Lean source hashes. The other seven owned roots, normal workflow, contribution manifest, packager/verifier, common gates, and build configuration retain their previous reviewed bytes. The four staged removals are the separate temporary diagnostic workflow and its three diagnostic-package files; none belongs to this acceptance source profile or the normal nine-root check. The original diagnostic history and artifacts remain the record of those experiments.

This addendum certifies source fidelity only. Publication of these exact bytes, all nine fresh-root checks, the exhaustive actual public-type/origin/axiom transcript, and original-artifact review remain separate acceptance requirements. No implementation, live metadata, manuscript, compiler limit, or common gate was edited by this reviewer, and no Lean process was run.

## Relative nonnegative-neck binders: statement alpha-renaming only

I independently reviewed `SelectedRelativeApplication.lean` against published source `7d116e09a668fd4c1acbe32221989f28c173642f`. **PASS for mathematical fidelity.** A complete byte comparison shows exactly two changes: the nested quantified statement binders at lines 156 and 161 are renamed from `hT` to `_hT` and from `hT'` to `_hT'`. Their types remain respectively `0 ≤ T` and `0 ≤ T'`, in the same positions after their independently quantified real neck lengths. Every other byte in the file is identical to the published source.

These are alpha-renamings of bound proof variables, preserving the theorem's mathematical type and all material hypotheses. Neither nonnegativity assumption is removed or weakened. The proof remains byte-identical, including `intro T hT c u T' hT' c' v` and both calls to the original cap producer using the introduced `hT` and `hT'`. Consequently the independent necks, zero-neck coverage, parameter pairs, original full endpoints and translated data, common chart choice, retained cap witnesses, physical area, and original graph-degree evaluation are unchanged. No linter, quotation check, compiler flag, or strict gate is disabled or altered.

The exact reviewed source SHA-256 is `ee6fd8c84b032ebf6dab0100580756cc78ac006144a94759e37021b528a481c8`; the public declaration lines remain 103 and 140. New pending profile `reviewed_relative_nonnegative_binder_names` changes only this one source hash among the eighteen previously reviewed pins. All other owned roots, the audit, normal workflow, contribution manifest, common gate, and build configuration retain their reviewed bytes.

This is source-fidelity review only. The preceding native run's strict warning failure is not acceptance of these repaired bytes. Exact-source publication, all nine fresh-root checks, the complete actual public-type/origin/axiom transcript, and independent review of the original successful artifact remain required. No implementation, live metadata, manuscript, or build gate was edited by this referee, and no Lean process was run.

## Public-type evidence: print deep terms and reject omissions

I independently reviewed the `Audit.lean` diff against published source `7d116e09a668fd4c1acbe32221989f28c173642f`. **PASS for source fidelity and the strengthened evidence requirement.** Every byte outside the single type-rendering/options/guard block is unchanged. The required public-head inventory, actual owners, direct public/import-all checks, export and kind checks, closed-type check, type fingerprints, recursive axiom collection, per-origin enumeration, row schemas, and aggregate accounting are identical. No mathematical declaration or proof is changed by this audit repair.

The original `7d11` incremental log contains 28 public rows, but some readable types omit material expressions: the retained relative type ends before its conclusion, the selected relative cap type ends after the late-cut prefix, and the selected ordinary cap type contains omitted class terms. That log has independently rehashed SHA-256 `909f85096a6cf230c75ab40e5d11e5166b1478f7311353b2f364c079a48658d0`. Its actual execution is useful diagnostic evidence, not a complete public-type review or successful strict/fresh build.

The pinned Lean `v4.36.0` [delaborator options](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/PrettyPrinter/Delaborator/Options.lean) register `pp.deepTerms` as false with depth threshold 50 and `pp.maxSteps` as 5000. The pinned [delaborator implementation](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/PrettyPrinter/Delaborator/Basic.lean) separately omits terms for depth, proof hiding, or a reached printing-step limit. The reviewed change locally sets `pp.deepTerms = true`, `pp.maxSteps = 1000000`, and `pp.proofs = true`, while exposing lambda and let-bound variable types through `pp.funBinderTypes` and `pp.letVarTypes`. It preserves ordinary notation and implicit-argument conventions. The finite printing budget is not an unbounded-printing assertion: the subsequent guard rejects any remaining `⋯` before emitting that public row. Thus another cutoff fails the audit instead of silently presenting a missing conclusion as complete evidence.

I checked the exact APIs against pinned [Options.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Data/Options.lean) and [String/Search.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/String/Search.lean): generic `Options.set` accepts the explicitly typed natural-number printing budget, `setBool` sets the registered booleans, and `String.contains` accepts the literal omission character. Their reviewed Git blobs are respectively `a24bc37347eda710136aae805e6a7f33e07ac1b2` and `8df09fbd42b7a7e641edd3287740a8f2c8ed49ec`; the delaborator options and implementation blobs are `4475cbe095664e277abe916a551a472f7177a2fb` and `e87733225cc617102091038a60873514f8df2a02`.

The exact `Audit.lean` SHA-256 is `8f262422889819dacc8f3d7b65da33453576941a901fe14e0ac7098164530783`. Combined pending profile `reviewed_relative_binders_complete_audit_types` also includes the previously reviewed relative statement alpha-renames at source SHA-256 `ee6fd8c84b032ebf6dab0100580756cc78ac006144a94759e37021b528a481c8`. Exactly these two of the eighteen source hashes differ from the published `7d11` projection-notation profile; all public declaration lines and material contracts are unchanged. No global compiler/heartbeat/linter setting, normal build root, common gate, or workflow changes.

This addendum does not certify the new audit has run or that the repaired public-type transcript is complete. Publication, all nine strict fresh roots, the actual omission-free public-type/origin/axiom transcript, and independent review of the original successful artifact remain required. Readable printing still intentionally omits ordinary implicit arguments; the retained exact type fingerprint and original defining sources support the accompanying mathematical contract review. No Lean process or implementation/live-metadata edit was performed by this referee.
