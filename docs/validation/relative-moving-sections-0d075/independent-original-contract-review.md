# Independent original-contract and source review

Action: `continuation-analysis--parameter-sections`; claim #170.
Reviewer role: independent contract reviewer `claims_scout`.
This review is mathematical source review. It does not assert compiler or artifact acceptance.

## Reviewed source snapshots

| Source | SHA256 |
| --- | --- |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionJointReadout.lean` | `86e377482b2b1e1eaec59973910fcd0e4fef9beceb1547488fd0f416008e5daf` |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingReferenceGeometry.lean` | `4562ca8ad364c3d4a120cb5019e93aceea2a5461fe6c97003dc57bd2a7195276` |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingReference.lean` | `9e75b1a2fe77b3a26815cb5be79258af8cfd02b600be4a2606a9e8b01f18252b` |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingNormalize.lean` | `4abc01e587d76b369fdeb379c5a5491838bf44bffce92226e63fc1446c102603` |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingCoefficients.lean` | `e4cc4140ebe1ce6c3d9774fe93880f66ede1d32c88030f4fe6af08f58c778f2d` |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingZero.lean` | `be0b250975008313edac2d1ed08601555ebee38a67f9c6bb99a0a6df3e6aefae` |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingReferenceTransport.lean` | `aa8a8ac8564ca103f8de6cd44e6a0945d565ae5119a4d73644b1ec80fcc04db6` |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingAttachment.lean` | `aa067727c1225413acd8ac0a6356a5d1928749e1a7c17722ed06675720c1f57b` |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingEndJets.lean` | `af27f6ae99831dd3d915614069c2427d2b17b27776826838da3cb8475ce5d702` |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingReferenceSelected.lean` | `2db62b329d8bc7ae3ab1efb029ea41a5c1b4622b159c7aa8c28dec8995f03381` |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingSelectedAttachment.lean` | `485e3e6b685fb158d0ae666cc65b7d8cdf96fae987a45e4d8611dcb8e7a4ecad` |

## Original contract

The full native residual of the same original H_tau,c must be jointly smooth in the original state, geometric homotopy parameter and permitted relative perturbation parameter. The original catalogue also retains full chords, actual moving tracks, the parameter tangent in the same frame and completion, and local native zero correspondence including relative boundary charts. Its three original prerequisites remain unchanged. A narrower constructed implication cannot close the action.

The manuscript's current section 3.1 uses `translatedData`: two relative Hilbert directions, with the original selected bplus and bminus held fixed and shifted by the original relativeScale. The older `selectedData` uses one central perturbation and is a distinct family. The construction must not identify these families without an explicit mathematical bridge.

## JointReadout source finding: pass

`jointVertical` varies only the state displacement. `jointHorizontal` varies only the spatial feature while holding the homotopy parameter and displacement fixed. The resulting `jointPrincipal` and `jointZeroth` retain the derivative and value of the same parameter-dependent readout. Both horizontal source derivatives remain in the zeroth coefficient. The joint smoothness argument includes the parameter in the actual differential of the physical readout; it does not assume the desired coefficient smoothness.

The Hilbert parameter P is separate from the finite spatial feature X. No finite-dimensionality or properness of the Hilbert parameter is assumed. The finite-dimensional assumptions are on the physical fibre and ambient coordinate target, as needed for the smooth left inverse.

The native-matching theorem specializes the actual joint readout at the same parameter a, retains the whole radius of S(a), and derives both native coefficients from the exact tube readout and actual source saturation. The target coefficient equalities are conclusions, not premises. The generic readout, injective domain and saturation are explicit inputs at this layer and must be constructed in the original-family application.

## ReferenceGeometry and Reference source finding: pass

The actual original solution u at finite neck T0 is pulled back by the exact relative gauge T0 to 0. This is only a spatial coordinate change: no claim is made that the pulled-back map solves the identity-neck equation. The inverse gauge returns the original map. Both complete chord paths remain fixed and every sphere factor is unchanged.

The planar frame is the constant complex frame. Sphere frames and the original ambient-position first jet receive boundedness from the supplied original full end jets. The compact clock has genuine zero tails, yielding a bounded first derivative. The construction never assumes the requested reference finite readout or completed nonlinear coefficient realization.

A compact tube and coefficient radius are selected once. The retained finite readout, background, open domain and final weighted tube all use that same radius. Pushing Raw by the actual gauge 0 to T0 produces the physical reference S. The readout is exact for every displacement in S's ball, its source clock agrees after the fixed bounded-length saturation, and the sphere-nonzero ambient domain is invariant under the planar shear. The state completion retains the original weight. The boundary planes are checked against the actual gauge-image branes, and full input/output paths and both supports are retained.

The initial fixed lower embedding condition is explicit: its range equals the zero-neck profile support for every compactified source point. The paper-specific attachment must instantiate that condition with the actual retained geometric embeddings. The upper gauge is the identity on the upper side; the gauge-image formulation in the tangent fields does not permit a different upper brane.

## Retained raw-geometry revision source finding: pass

The revised `MovingReferenceReadout` exposes the very same compactFeature, original pullback frame Fr, lower/upper membership proofs, compact tube T, literal trace-plane equality, raw weighted tube Raw, unchanged radius, raw map at zero, origin frame and gauge relation previously constructed internally. Every new constructor field is filled by its existing local witness. No second choice, new analytic premise or extra restriction was introduced. The raw reference feature first-jet bound retains the actual Bb/hBb/hB proved for the selected Fr; it is not a bound for an independently reselected frame.

This revision closes the retained-geometry interface obstruction identified by the independent native-chart reuse review. It allows future inverse-chart, energy and same-frame derivative consumers to refer to the exact original chart. It does not by itself prove completed-zero native recovery or joint atlas coverage. The original source snapshot is preserved, and the reviewed revision is stored separately as `source-review-snapshot/NativeRelativeContinuationSectionMovingReference.rev2.lean`.

## MovingNormalize, MovingCoefficients and MovingZero source finding: pass

`fullAmbientNormalize` keeps the complex planar coordinate and all sphere positions. Its smoothness is asserted only on the exact open nonzero-sphere domain; its arbitrary total extension at zero is not used for native matching. Inclusion is a genuine left inverse.

`moving_coefficients_of_retained_readout` constructs G and F using the same actual parameter-dependent readout, full ambient normalization and literal translatedData. It derives all four coefficient obligations. The original, possibly nonsplit complex structure of A is retained; no central product splitting is assumed. The actual translated Hamiltonian is jointly smooth in both original Hilbert directions. The original coefficient domain is preserved for every parameter, while native physical matching is correctly confined to the fixed finite-neck neighborhood. The source clock cutoff, readout radius and background jet are retained.

`MovingZero` holds S's completed coordinate source, value reader, weak derivatives, radius and core fixed. Only physical maps, inverse frames and native G/F coefficients are postcomposed by the parameter gauge. This is the correct moving-tube chain rule; the coordinate weak derivative must not itself be replaced by a physical-gauge derivative. Smooth-core zero equivalence follows from the actual residual readback, continuity and the open-strip measure; arbitrary completed zero recognition gives the original coordinate weak equation. The module explicitly leaves completed-zero smooth recovery and native-chart coverage open.

`MovingReferenceTransport` retains the full original chord paths and both physical boundary carriers at every later neck. Its tangent formulas use the actual composition of the two gauge motions, identified by the exact clock cocycle, so no additional boundary embedding is chosen. The upper side remains the original fixed support. These are geometric readbacks, not new equation assumptions.

## MovingAttachment source finding: pass

`exists_movingRelative_nativeContinuationSection` constructs one C, completed section Psi, state derivative L and parameter derivative Bparam from the original solution u, original full end jets, nonnegative retained weight, nondegenerate original form and genuine fixed boundary embeddings. No finite readout, coefficient smoothness, coefficient readback, background domain, coefficient freezing or section-realization hypothesis survives in its statement.

The full parameter derivative contains both the varying physical map and inverse frame. Its smooth-core residual identity and zero equivalence use the same literal translatedData and relativeMovingTube. The weak-zero conclusion uses C's original fullBoundedValue and coordinate weak derivatives. The original boundary and complete-end information remains in this same constructed C; its transport lemmas expose the data at every later neck. The outer existential does not reselect the continuation datum, weight, frame family, endpoint or completed state.

The theorem correctly separates global smoothness of the auxiliary cutoff extension from local equality with the actual physical residual on movingNeckNeighborhood. It establishes a constructed moving relative-section theorem. It does not assert a native atlas for arbitrary completed zeros, and the original blueprint action must remain Open until its full contract is independently fulfilled.

## MovingEndJets source finding: pass

`movingRelativeContinuation_fullEndJets_of_actualRates` supplies the generic hEnd requirement for the actual translated roundtrip family. Its exact tails retain the original autonomous datum, and both complete endpoint paths lie on the same starting brane of the roundtrip. The forward case reads the outgoing original brane at both ends; the reverse case reads the incoming original brane at both ends. The signs in ContinuationEndJetsAt preserve the repository's full-path orientation: input at the positive end and output at the negative end. The theorem invokes the original endpoint witnesses at their actual rates and records the existing strict weight margins.

`movingRelativeContinuation_fullEndJets_of_retainedRates` specializes those facts to the same original hQ, W, stage, p and b, using EdgeMemberSpectralRateWeight at the unchanged delta. It neither chooses a new smaller weight nor independently replaces the endpoint datum or asymptotic witness. Both relative Hilbert directions, both selected comparison parameters and every finite neck remain quantified. These theorems make a genuine reduction: full end jets are conclusions from the original rate evidence, rather than a new unexplained analytic premise in the moving application.

The local trace-atlas instances select the already installed cylindricalTraceSmoothAtlas and its existing smoothness theorem. They are part of the exhaustive actual-origin audit even though the public API inventory contains the two paper-facing theorem heads.

## Retained moving specialization source finding: pass

`MovingReferenceSelected` instantiates the fixed lower embedding at the actual identity-neck profile and the original upper embedding on the same retained member. `retainedReferenceLowerGauge_eq_actualLower` and `retainedReferenceUpperGauge_eq_actualUpper` identify entire brane records, including carrier and charts, rather than only their support sets. Their gauge clocks use the exact difference between the new and identity-neck profiles; the cocycle identity leaves the original sphere factors unchanged. The two displaced tangent readbacks therefore refer to the literal original lowerSlice and upperBrane at every finite neck.

`exists_retainedMovingReferenceReadout` and `exists_retainedMovingRelative_nativeContinuationSection` reuse the original hQ, W, stage, p, b, retainedData, buffered window, Kplus/Kminus, bplus/bminus, full input/output Hamiltonian chords and delta. The existing retained spectral-rate witnesses derive full end jets; neither theorem assumes a supplied finite readout, coefficient smoothness/native matching or target section realization. The constructed section uses the complete parameter `(T,(cplus,cminus))` and the literal manuscript translatedData. The displayed `RetainedMovingNativeSectionAt` definition transparently expands the exact completed section, derivatives, core residual, core-zero equivalence and completed weak-zero statement, so the public consumer does not conceal a weaker private predicate.

Both local cylindrical trace instances select the established original atlas. These instances and every generated or private declaration are included by actual origin in the exhaustive audit. This specialization removes the previous arbitrary-embedding attachment gap for the retained moving roundtrip, while leaving completed-zero/native-atlas recovery and coverage explicit.

## Full-action gaps that must remain visible

`ContinuationStripFullEndJets u delta` remains explicit in the general reference/section constructors and in the preexisting compact attachment. The new MovingEndJets theorem now derives it for the actual moving translated roundtrips from the original retained endpoint-rate evidence. The new retained original-family consumer supplies the actual common-weight/rate witnesses and original endpoint geometry for these moving roundtrips. The generic hEnd assumption alone must not be reported as unconditional coverage of every compact and moving H member. No smaller weight or independently selected continuation datum may replace those witnesses.

Native smooth-core zero equivalence and a regional completed weak equation are useful intermediate conclusions. Full local native zero correspondence also needs the actual relative boundary chart, completed-zero regularity and the appropriate converse/readback on the same family. Existing selected-K native chart coverage cannot be silently applied to relative-H members.

The new coefficient and section attachment discharges joint G/F smoothness, full native coefficient readback, actual local freezing and the full parameter tangent from the original native centre. Both the varying physical map and varying inverse frame remain inside the derivative. This is stronger than merely rewrapping the coefficient inputs of the preexisting `moving_section_realizes` assembly theorem.

## Scope and manuscript

No manuscript mathematical error is established by these sources. The current translatedData formula agrees with the manuscript. Local finite-neck source cutoffs are appropriate: one cutoff need not serve all arbitrarily large necks. A cutoff-defined extension may be smooth on a larger parameter set, but the original physical residual is asserted only on the proved parameter neighborhood. The original action remains Open while any full-action obligation above or executable acceptance remains unresolved.

## Executable evidence requirements

Every owned implementation root and the dedicated audit must pass fresh strict compilation. Reused inputs require the common exact source/configuration/import/output qualification. The audit must inspect every actual-origin declaration, including private and generated declarations, permit only propext, Classical.choice and Quot.sound recursively, verify every required public head's visibility/origin/kind, print full public types and relevant definition bodies, and include each new record's constructor type. Exact source, command, receipt and output bytes must be preserved. Cache hits or this source review alone are not mathematical publication acceptance.

The exact established-theorem reuse path and the remaining relative native-chart interface obligations are recorded in `completed-zero-reuse-review.md`. This is a roadmap, not a claim that those missing adapters have been proved.

## JointReadout elaboration repair source finding: pass

The reviewed second JointReadout source replaces two direct rewrites by explicit typed `fderiv` equalities obtained from the same existing `HasFDerivAt` proof. This reconciles the syntactic composition `q ∘ Prod.mk a` with its definitionally equal lambda. Neither theorem statement, hypothesis, definition nor mathematical dependency changes. The first snapshot remains preserved and the revised proof bytes are recorded separately. Compiler acceptance still depends on the final fresh strict run.

## Repairs after the first hosted run: source finding pass

The full seven-file diff against frozen source commit `7111b973ca114feec5f479d374e32fcfe90ae160` was independently reviewed. `JointReadout` explicitly omits two unused finite-dimensional instances, for E and A, from the vertical/horizontal specialization identities. Those two helper statements become more general; no lint is disabled and the finite-dimensional requirements of the actual left-inverse construction remain intact.

`MovingNormalize` explicitly imports the already used private normalization/frame lemmas and simplifies the identity embedding in the inclusion proof. `MovingReferenceGeometry` removes an unused private namespace opening, parenthesizes local-notation projections, and states its comparison using the actual composed function. `MovingReference` adds the required private-lemma imports and parenthesizes the same ambient-inclusion projection. These repairs change no normalization, tube, frame, feature, radius, state completion or selected witness.

`MovingEndJets`, `MovingReferenceSelected` and `MovingSelectedAttachment` fully qualify the intended selected-comparison lower track, expand the existing retained-family structure notations in the dependent variable declarations, and parenthesize buffered-window field projections. The original datum, full chords, retained weight/rates and conclusion predicates are unchanged. No target theorem is introduced as a premise.

All four newly explicit direct dependency imports already belong to the exact inherited cohort and retain their qualified source hashes. The implementation/audit scope remains eleven plus one. Seven new immutable source revisions are recorded in `round-2-source-review.json` and the snapshot manifest; every earlier snapshot remains available. The first hosted run's one strict `MovingZero` success does not replace fresh checks of this repaired contribution or the still-blocked exhaustive audit. The original action remains Open.

## Additional same-frame Fredholm interface obligation

The same-chart Fredholm attachment additionally needs `MovingFrameRotationData` for the exact retained `referenceFrame`. Its definition in `NativeSelectedContinuationFredholmCertifiedMovingFrame.lean` includes the actual two `SphereStripTransport` witnesses and product transport, their `SphereStripCertifiedTails`, and exact equality of the supplied frame matrix with the resulting retained-frame product. The accepted `actualMovingRetainedChart_isFredholm` takes that certificate explicitly.

The current `ReferenceGeometry` obtains its sphere frames from the older bound-only existence theorems, and `MovingReferenceReadout` retains that frame and its bounds but no transport certificate. Exposing Raw/F/T therefore solves the raw inverse/readout interface without yet meeting this additional hypothesis for the same frame. A later attachment must retain the certified transport provenance in the actual frame construction, or prove an explicit same-frame comparison; independently selecting a certified replacement chart would not prove Fredholmness of the already constructed derivative. The actual clock/cutoff and G/F provenance adapters remain separate obligations. This is a roadmap qualification, not a defect in the current bounded-readout/section conclusions, and changes no Lean source or manuscript.

## Coordination boundary for the certified-frame adapter

The index lane explicitly owns the one-certified-frame/shared-tube adapter in [PR #168](https://github.com/gexahedron/unit-vector-flows-lean/pull/168), with reported checkpoint `8c3790e25b2ec812bb274505c4c35ee33c355432`. Its [coordination comment on issue #170](https://github.com/gexahedron/unit-vector-flows-lean/issues/170#issuecomment-7566319724), independently retrieved for this review, describes retaining both exact source features, `T + 1` for the frozen analytic consumers and `|T| + 2` for the supplied-S joint coefficient theorem, obtaining both coefficient neighborhoods before Raw, and choosing one positive minimum radius. The intended Raw/S is constructed once from one certified frame and compact tube. This is an ownership and interface report, not acceptance of an uncompiled adapter.

The relative T-to-zero inverse centre used here and the index lane's absolute outgoing-profile inverse centre are distinct constructions, including in the reverse case at `T = 0`. Their independently selected C records must not be identified by existence alone. Later integration must use the shared witnesses supplied by the accepted adapter, or prove explicit equalities preserving the actual source, target, frame, centre, radius, clocks and coefficient readbacks. Our lane retains responsibility for joint G/F construction, completed-zero recovery and the native atlas; the index lane's adapter work must not be duplicated or counted as completed here. Both action-status and executable-acceptance qualifications remain unchanged.

## Repairs after the second hosted run: source finding pass

The three changed roots were independently compared with published source `8557e54401d9f591244da5bdba4681010a1d7056`. In `JointReadout`, `mem_jointDomain_iff` now explicitly omits the same unused finite-dimensional E/A instances already removed from its vertical derivative helper. Its conclusion and proof are unchanged, and the helper statement becomes more general. The finite-dimensional coefficient construction retains its original assumptions.

`MovingNormalize` explicitly identifies the source set `{x : Vec3 | x ≠ 0}`, the singleton-product normalization target, and the exact composed `ContMDiffOn` function. These annotations resolve the source-set metavariable exposed by the second run without changing the map, domain or smoothness conclusion. `MovingReference.referenceJetProper` supplies the existing canonical real normed-space structure on the expanded feature type, its self scalar-commutation instance, the standard continuous-linear-map normed space and its product instance before applying finite-dimensional properness. These are local instances inside the existing proof; no metric, norm, frame, compact tube or geometric witness is changed or added as an assumption.

All eleven implementation sources were checked against their current immutable snapshots, and all imports plus the exhaustive audit source remain unchanged. The three prior snapshots are preserved and new revisions are recorded in `round-3-source-review.json` and the manifest. Fresh strict compilation and the exhaustive actual-origin audit are still required for this repaired source set; the original action remains Open.

## Repairs after the third hosted run: source finding pass

The exact proposed Reference blob `7d0c34c4d37c88e4560ad8f96c42da9d87fead75` and Coefficients blob `39679e4deaebd19babf16dcfa5f2c2b6365b3e48` were independently compared with published source `296c03668280f3a7fe01d8da02beb4c224be055e`. The Reference change inserts only the canonical `ContinuousLinearMap.module` local instance before the existing continuous-linear-map normed-space instance inside `referenceJetProper`. The pinned Mathlib source defines that instance from the existing pointwise `FunLike.module`. It introduces no new scalar action, norm, metric, public head, geometric witness or theorem premise.

The Coefficients change expands the existing Index-dependent `Model`, `Target` and `Fibre` notations in the variable binder into their literal defining expressions. This binds every occurrence to the same original Index and resolves the reported captured-notation variable elaboration problem. The original form and nondegeneracy premise, continuation families, both Hilbert parameters, weight, trace planes, tube and reference neck are unchanged. The full theorem statement and proof after the binder, all imports, and the local Fact/norm_num declaration are byte-identical; the latter remains in place until an independent non-cascading diagnostic establishes that it is unnecessary.

The previous snapshots remain preserved, and the exact proposed bytes are recorded as Reference revision 5 and Coefficients revision 2 in `round-4-source-review.json` and the snapshot manifest. No executable acceptance is inferred from this source review. The recovered third-run evidence and a fresh run of these repaired sources require independent verification, including the still-pending exhaustive actual-origin audit. The original action remains Open.

## Repairs after the fourth hosted run: source finding pass

The two changed sources were independently compared with the exact frozen `ef8e08d8f6918e0fa2285c1ad0713dc47acfab21` snapshots in hosted run `48416602614`. The independent artifact review confirms six fresh strict successes, two failed roots and four blocked roots, including the exhaustive audit. All 4,992 regular archive members, the twelve frozen source/configuration inputs, 2,456 inherited receipt/log pairs and all 36 successful fresh output parts were reconciled. This is compiler progress, not acceptance of the whole contribution.

`MovingCoefficients` only qualifies two intended names: the local product model is supplied explicitly to `ModelWithCorners.prod`, and the tangent-endomorphism bundle constructor is explicitly `Bundle.TotalSpace.mk'`. The original ambient extension, translated datum, full parameter variables, smoothness conclusion and proof construction remain unchanged. The existing CompactCoefficients supplier uses the same bundle map.

`MovingReferenceTransport` first proves the existing gauge cocycle as an equality of embedding functions, then applies `congrArg` to the record update `{ B with embedding := e }`. The definition of `BraneData.continuationGaugeImage` is precisely that update. Thus the conclusion retains equality of the entire actual brane record, including its source carrier, model, topology and charts; it is not reduced to equality of supports. The same proof uses `sectionGaugeMotion_comp` at the original point `B.embedding x`. The dependent variable binder expands the existing model/target aliases literally, resolving the captured D notation error while retaining the same D, smooth embeddings, form, datum and full chord paths. No premise or theorem head changes.

Coefficients revision 3 and ReferenceTransport revision 2 preserve the exact repaired bytes, with all previous snapshots retained. `round-5-source-review.json` contains all eleven current origin entries, with snapshot paths resolving by the audit checker's actual path rule. The default snapshot manifest is updated consistently. All imports, the dedicated audit, its fifty required public heads and thirteen expanded bodies are unchanged. Fresh strict compilation and the complete actual-origin audit are still required; the original parameter-sections action remains Open.

## Repairs after the fifth hosted run: explicit generic premise and source-instance review

Independent review of hosted run `48423866594`, at source `57808ea6249d7581486070b237968735ababe1b1`, confirms six fresh strict successes, two failed roots and four blocked roots. The exhaustive audit did not execute. The exact provider ZIP, inner TAR, all 4,992 regular members, twelve frozen source inputs, 2,456 inherited receipt/log pairs and all 36 successful fresh output parts were independently reconciled.

`MovingCoefficients` now uses `include hform in`. This is a real generic theorem-premise retention: the already-declared `hform : form.IsNondegenerate` becomes a parameter of `moving_coefficients_of_retained_readout`, as required by its existing Hamiltonian smoothness supplier. The prior failed elaboration reported that `hform` was absent from the theorem context. This is not merely a body-name correction, and the review does not describe it as leaving every generic hypothesis unchanged. The generic attachment already takes and explicitly passes this premise; the selected attachment already proves it from the product symplectic form. Thus the actual selected theorem and paper-level construction acquire no new assumption. The other change explicitly identifies the existing pair `(background z, x)` in the domain hypothesis; it selects no new witness.

`MovingReferenceTransport` removes the unused source `Boundaryless` and manifold instances reported for the endpoint and side lemmas. Each tangent lemma keeps its same-brane manifold instance while omitting the opposite one and both unused source boundaryless instances. The existing `postcomposeContinuationGauge_tangentAt_displaced` supplier requires precisely the same-brane manifold instance. Adding `relativeMovingTube` to the two `simpa only` lists unfolds the same existing postcomposition; the literal map, brane record, tangent planes, radius and endpoints remain unchanged. No lint is disabled and no proof placeholder is introduced.

Coefficients revision 4 and ReferenceTransport revision 3 preserve these exact bytes. `round-6-source-review.json` contains all eleven current origins with paths verified against the audit checker's actual snapshot-resolution rule; every earlier snapshot remains preserved. The unchanged dedicated audit retains fifty public heads and thirteen expanded bodies. Fresh strict compilation and complete actual-origin audit are still required. The original parameter-sections action remains Open.

## Repairs after the sixth hosted run: original telescope and instance budget

The authenticated full job log for run `48427760795`, at source `6e2c4d2df363d4a3f933c4f61548be97f104e86b`, shows ten compiler invocations: eight without diagnostics and two with errors. The final implementation consumer and exhaustive audit were not invoked. The original strict-results, receipt, output and archive bytes have not yet been independently extracted for this run; the counts recorded here are log observations, not receipt-authenticated acceptance. Both preceding blockers, MovingCoefficients and MovingReferenceTransport, were reached without diagnostics.

MovingAttachment adds only `set_option synthInstance.maxHeartbeats 240000`. Deleting that single line reconstructs the old source byte for byte. Imports, theorem statement, hypotheses, proof bodies and selected witnesses are unchanged. Five synthesis diagnostics explicitly reached the default 20,000-heartbeat limit; the separate product-instance diagnostic at line 82 did not state a timeout. The next fresh compiler run must determine whether the budget increase resolves every reported instance problem.

MovingReferenceSelected explicitly instantiates the two local gauge expressions at `D := RemainingDart edge`, matching the actual supplier's named parameter. Its original dependent family binders are expanded literally. The RetainedMovingReferenceReadout abbreviation now explicitly binds the same retained data, window, stage, perturbations, two families, full chords and native strip in the positional order already used by callers. The RHS retains the actual original buffered window, lower and upper embeddings, support, native strip and weight. The full downstream tangent and existence theorem portion is byte-identical. No independent chart, frame, datum or endpoint is selected.

The prior failed abbreviation produced a generated-placeholder diagnostic and rejected hQ where its inferred first explicit argument was real. That log does not isolate a unique underlying cause. This repair removes the inferred-telescope and captured-alias ambiguity; the review does not claim kernel-level type equality with a failed declaration or introduce a new mathematical hypothesis. An initial unintegrated candidate with the wrong named gauge argument was corrected before approval; both original and superseded identities remain documented in the repair report.

Attachment revision 2 and ReferenceSelected revision 3 preserve the independently reviewed bytes. The round-seven review contains all eleven current source entries, and the nested snapshot manifest preserves every prior revision. The common compiler controller, contribution manifest, exhaustive audit, fifty public heads, thirteen expanded bodies and recursive axiom policy are unchanged. Fresh strict compilation, exact artifact qualification and actual-origin audit reconciliation remain required. The original parameter-sections action remains Open, with all three prerequisite links unchanged.

## Repairs after the seventh hosted run: canonical structures and original endpoint support

The complete provider log for run `48438078134`, source `49ab0de87f1a644e132a9e6dedb37ce2897f1921`, records eight compiler invocations without diagnostics, two failed roots and two blocked checks. The audit was not invoked. Provider metadata confirms completed/failure and artifact `16352301269`; independent physical ZIP/inner-TAR/receipt reconciliation remains pending. These counts are log observations, not full contribution acceptance. The previous checkpoint's in-progress observation is historical.

MovingAttachment binds the existing weighted-state and state-times-parameter normed spaces through the same `Submodule.normedSpace` and `Prod.normedSpace` constructors used by the compiled Moving supplier. Its reference-jet binding repeats the exact feature, commuting scalar, module and continuous-linear-map instances already used by the compiled `referenceJetProper` proof, followed by the canonical product instance. A fourth binding gives the corresponding jet-times-original-fibre product. All four declarations are private local instances. Public theorem types, bodies and imports are byte unchanged; no different norm, scalar action, selected witness or hypothesis is introduced. This addresses actual missing-instance diagnostics after the prior heartbeat failures disappeared. A rejected, uncommitted candidate with JavaScript-style comment markers was corrected to Lean comments before final review.

ReferenceSelected changes only `rw [hprofile]` to `rw [hprofile, originalMovedLower]`. The definition expands to the identical `chordFinalLower (originalHeightData … (∅, false)) G.vertexConstraint` displayed in the compiler goal, with no new brane or endpoint data.

SelectedAttachment was blocked and uninvoked. It contains the same endpoint equality and uses the same concrete weighted-state/product calculus domains. Its two private local canonical state instances and identical support unfold are anticipated source repairs; they are not described as fixing an observed SelectedAttachment compiler diagnostic. Separate inspection finds no concrete mismatch with the now explicit retained-reference telescope, so it is left unchanged. The original nine-conjunct contract and full Hilbert parameter directions remain intact.

Attachment revision 3, ReferenceSelected revision 4 and SelectedAttachment revision 3 retain all earlier snapshots. The round-eight review lists every one of the eleven current source origins. The contribution manifest, common controller, dedicated exhaustive audit, fifty required public heads, thirteen expanded bodies and recursive axiom allowlist are unchanged. The audit must enumerate all actual-origin declarations, including the new private canonical instance declarations; no frozen declaration-count shortcut is permitted. Fresh strict compilation and independent evidence reconciliation are required. The action stays Open with its three original prerequisite links and blueprint layout unchanged.

## Repair after the eighth hosted run: explicit canonical smoothness dictionary

Run `48443628469`, proof `d92320757dc7317e5f3483ca6895909ea7214820`, reached ten compiler invocations. The original log records nine without diagnostics and one failure, at MovingAttachment line 116. SelectedAttachment and the exhaustive audit remained blocked. The downloaded archive's strict-results agree with these counts; durable publication and independent complete evidence reconciliation remain required.

The only implementation change expands the first `ContDiffOn` application to supply its existing normed-space dictionary explicitly. It binds the same weighted submodule through `Submodule.normedSpace`, then uses `Prod.normedSpace` on the original state-times-parameter domain. This is the exact construction already used by the compiled `moving_section_realizes` supplier, specialized to the retained C. It introduces no new norm, scalar action, analytic premise, parameter restriction or reference choice. The proof body, imports, other conjuncts and local instance declarations are byte unchanged. The elaborated declaration still requires a fresh compiler result.

The revision-4 Attachment snapshot and the complete eleven-entry round-nine source review preserve every earlier snapshot. All other implementation roots, the contribution manifest, common controller, exhaustive origin audit, fifty required heads, thirteen expanded bodies and recursive axiom allowlist remain unchanged. The actual audit must include all declarations originating from these modules, including private instances. The original action remains Open with all three prerequisite links and the blueprint layout unchanged.

## Round ten: selected-family elaboration repair and new compiler frontier

The first fresh selected-family invocation at source
`cdce14e4c799e9612f29cf095e6f989f68a40e2d` reached a captured family-binder
elaboration failure. Ten other implementation roots passed, including the
joint-section Attachment. The exhaustive actual-origin audit was blocked.

The only active source change expands the selected family binder block
literally and supplies the same canonical restricted/product smoothness
dictionary as the passing supplier. The exact two-span diff has independent
source review in `selected-attachment-round10-independent-source-review.json`.
The actual failure was binder/placeholder inference, not an observed missing
NormedSpace error. No public mathematical premise, original family, endpoint,
weight, residual, state, reference, chart, frame or completion is replaced.
All proof bodies, imports, options and existing private instances are unchanged.

The complete current eleven-source binding is `round-10-source-review.json`.
The unchanged exhaustive audit still must run on these exact revised sources;
this checkpoint claims neither complete contribution acceptance nor closure
of the original action. The three original blueprint prerequisites and action
status Open remain unchanged.

The earlier run-seven/eight archive additions have independent original-record
reconciliation. New run-nine and compact diagnostic raw logs and author-side
reconciliation are also preserved; their complete archive publication and
independent executable evidence review remain separate. The compact source
revision is research-only and is not added to the active eleven-root manifest.
