# Relative parameter Fredholmness: mathematical contract review

**Source review passes; compiler acceptance remains pending.**

Source: `2f751fa5f75d315371247d351ab3a42b77b2ca91`, tree `1a3488a5d24f650ffb55077506997ba2dfb4fc8a`. Current main: `ddf9be6c554ab60181fd0a97709930fd7aa34159`. This report does not promote the blueprint action or assert a successful compiler/audit result.

Mathematical contract and exact integration review; author of the moving contribution, independent reader of the reused compact construction and subsequent compact inference repairs.

## Exact target and paper

The target remains **Open** and its full record is identical to the earlier reviewed target. Sorted compact UTF-8 JSON SHA256: `331d0f7e6150f5c4ad565a79922117ab629b7706b2b25e209be6f103b4512096`.

> At fixed c, the derivative in state and the actual homotopy parameter for H_tau,c is Fredholm on its retained original completion.

For each fixed graph instance retain the exact required ordered endpoint data, full chord paths, original boundary labels or prescribed moving tracks, coefficient field and characters. K_b denotes one retained admissible family; K is its one selected regular member. Never replace an endpoint or reselect the datum independently in a downstream action. The fixed-parameter state block must be exactly the full continuation operator already identified for H_tau in the retained admissible family. Include the literal geometric parameter contribution and actual moving boundary variation, with the original weight. No zero-H ordinary operator may replace that block.

The [paper](https://github.com/gexahedron/unit-vector-flows-lean/blob/2f751fa5f75d315371247d351ab3a42b77b2ca91/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex) has the identical blob `e3e8e195aaad7acdf6435d6756e567a9e123a809` in current main and the proof source; its complete body was independently Git-blob hashed. No mathematical mismatch requiring a manuscript amendment was found.

- Paper lines 1583–1661: Original relative H_T,c, both selected members fixed, full selected structure, actual geometric neck and compact round trips with original endpoint Hamiltonians.
- Paper lines 730–742: State Fredholm index excludes external parameter directions; full ordered asymptotic operators are retained.
- Paper lines 3136–3176: One original admissible exponential weight and original local completion; universal onto-ness is separate.

## Construction and hidden assumptions

### native state

The raw engine proves exact equality of the completed spatial state derivative with its bounded jet operator before applying signed-end Fredholmness. The zeroth coefficient is the actual state derivative of the zeroth residual and is not assumed zero.

Source heads: `RawSection.stateOperator_ae`, `RawSection.exists_exactStateOperator`, `RawSection.stateOperator_isFredholm_of_signedEnds`, `RawEnds.stateOperator_isFredholm_of_actualNormalizedEnds`.

### compact same packet

One certified C and one RetainedCompactSectionConstruction P are returned together. P.nativeSection supplies the original section, state derivative, full parameter derivative and physical/weak zero recognition. Fredholmness is proved for P.linearization and the neck derivative of P.sectionMap on the same StripW1p delta P.reference.planes 4.

Source heads: `RetainedCompactSectionConstruction.nativeSection`, `exists_retainedCompactSectionConstruction_fredholm`, `exists_retainedCompactSection_geometricFredholm`, `OriginalCompactRelativeFredholmAt`.

### compact nonzero H

The compact construction assumes no vanishing of the outer strip Hamiltonian. Frozen-cap slice identities and actual Hamiltonian-flow endpoint normalization retain the full original A and its zeroth-order potential. Selected/ordinary/physical/final wrappers discharge spectra and full end jets from original packet fields.

Source heads: `CompactCertifiedFredholm.oneEnd`, `exists_compactEndAttachment_of_actualFrozenReadout_at`, `CompactCylindrical.exists_cylindricalFinalRelative_geometricFredholm`.

### moving actual ends

MovingSelected derives lower/upper support identities and Lagrangian geometry from the prescribed graph branes, transports only proof fields on unchanged full chords, obtains original spectral gaps and full end jets, and keeps one delta. Moving/MovingProduction attach actual translatedData and relativeMovingTube coefficients, both signed normalized ends and the retained frame/trace planes.

Source heads: `exists_retainedMovingRelativeSection_fredholm`, `actualRelativeMovingState_isFredholm`, `exists_actualRelativeMovingSection_fredholm`.

### moving zero H scope

The hZero used by moving end normalization is proved for the original retained autonomous endpoint datum by retainedData_hamiltonian_zero. It does not replace translatedData at a nonzero neck or remove the actual full potential or moving-boundary variation.

Source heads: `MovingSelected.exists_retainedMovingRelativeSection_fredholm`, `Moving.actualRelativeMovingState_isFredholm`.

### generic active choice

genericChosen obtains C/G/F and a proved Fredholm state block, invokes the original native section producer at that exact C, and proves equality of state operators by their identical AE native formulas. It then constructs stateFredholm. No target-Fredholm premise or equality of independently selected references is assumed.

Source heads: `Adoption.genericChosen`, `movingRelative_nativeContinuationSection_at_reference`, `moving_stateDerivative_native`.

### identity active choice

zeroChosen uses the original retained all-strip certificate on the identical zero-neck ordinary strip, adopts its certified reference, and proves L = C.linearization via certifiedMovingIdentity_stateDerivative. Both onto-ness and stateFredholm transfer from that original certificate. The original selected member/windows/weight are unchanged.

Source heads: `Adoption.zeroChosen`, `Adoption.zeroNeckOrdinaryStrip`, `certifiedMovingIdentity_stateDerivative`, `NativeCylindricalSelectedAllStripRegularity.RetainedProfileRegular`.

### real neck only

The literal active section is restricted by (x,tau) -> (x,(tau,p0.2)), fixing both relative Hilbert coordinates. Its derivative is the same state operator coproduced with the original parameter derivative restricted to the real coordinate. Fredholmness follows from finite-dimensional real stabilization after exact state attachment.

Source heads: `nativeSectionChosen_geometricDerivative_isFredholm`, `retainedMovingSection_at_regularMember_geometric_fredholm`.

### joint native projection

The enriched moving existential forgets only added coefficient/Fredholm evidence to produce RetainedMovingNativeSectionAt using the same C, literal section, state operator and parameter column. The active selector attachment additionally addresses the prescribed selected packet, so it is stronger than an unrelated existential construction.

Source heads: `exists_retainedMovingNativeSection_fredholm`, `retainedMovingNativeSection_of_fredholmConstruction`, `retainedMovingSection_at_regularMember_fredholm_and_identity`.

### weighted completion

Both sides keep the supplied delta and original boundary planes. The L4 codomain contains the explicitly exponentially weighted physical residual; no change of exponential weight or replacement of the W1,4 completion is made. Local tube shrinkage at the identity changes a chart neighborhood, not the retained Banach completion.

Source heads: `RetainedCompactSectionConstruction.sectionMap`, `RetainedMovingNativeSectionFor`, `Adoption.NativeSectionChosen.properties`.

### indexed peer constructor

The newly merged exists_indexedZeroSection uses the old NativeSectionChosen record literal. The sole compatibility change fills stateFredholm with the same hL equality and hCertificate.fredholm already used in its following conclusion. All nine native properties, full index and surjectivity conclusions are unchanged.

Source heads: `ContinuationIdentityFace.Selected.exists_indexedZeroSection`.

## The nine original continuation cases

The [original PaperContinuation source](https://github.com/gexahedron/unit-vector-flows-lean/blob/2f751fa5f75d315371247d351ab3a42b77b2ca91/JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean) was read directly. Each compact adapter retains the actual outer datum and allows the arbitrary original middle datum, so both round-trip orientations are covered.

| Constructor | Original outer datum | Adapter |
| --- | --- | --- |
| `ordinary` | Pminus.data s or Pplus.data s | `exists_ordinaryRelative_geometricFredholm` |
| `compactPhysical` | originalHeightData hRef upper hUpper a i | `exists_cylindricalPhysicalRelative_geometricFredholm` |
| `compactFinal` | literal originalFinalData hRef upper hUpper a i | `exists_cylindricalFinalRelative_geometricFredholm` |
| `ordinaryToIncoming` | ordinary P.data s or physical incoming originalHeightData ...(s,false) | `exists_ordinaryIncomingRelative_geometricFredholm`; `exists_cylindricalPhysicalRelative_geometricFredholm` |
| `incomingToOrdinary` | physical incoming originalHeightData ...(s,false) or ordinary P.data s | `exists_cylindricalPhysicalRelative_geometricFredholm`; `exists_ordinaryIncomingRelative_geometricFredholm` |
| `selectedCompact` | exact Q.data pminus i or Q.data pplus i | `exists_selectedCompactRelative_geometricFredholm` |
| `ordinaryToSelectedIncoming` | ordinary P.data s or exact Q.data p (s,false) | `exists_ordinaryIncomingRelative_geometricFredholm`; `exists_selectedCompactRelative_geometricFredholm` |
| `selectedIncomingToOrdinary` | exact Q.data p (s,false) or ordinary P.data s | `exists_selectedCompactRelative_geometricFredholm`; `exists_ordinaryIncomingRelative_geometricFredholm` |
| `selectedMoving` | retainedData hQ W p s b, both forward Bool cases | `exists_retainedMovingNativeSection_fredholm`; `retainedMovingSection_at_regularMember_fredholm_and_identity` |

### ordinary

Use the actual outer ordinary datum and pass the other original datum as arbitrary middle B; both Qf/Qr orientations and original bf/br are arguments.

Original OrdinaryStageAllStagesAdmissible packet; original endpoint spectra and EndpointEndJets, including the empty stage and chord-carrier full-stage case.

### compactPhysical

Actual physical lower/trace-end branes, full input/output and u.map; middle B and both selected members are unchanged.

Original hCyl.2 i endpoint spectrum/weight fields and cylindricalPhysicalEndpointEndJets.

### compactFinal

Its own chordFinalLowerBrane, actual final datum and full original final chords; no physical lower-brane substitution.

Original hCyl via retainedCompactCylindricalFinalSpectra and cylindricalFinalEndpointEndJets; original Hamiltonian-flow Lagrangian proof.

### ordinaryToIncoming

The actual outer datum determines the wrapper in each orientation. The incoming presentation casts only carrier membership by the proved trace-end/native-stage brane equality.

Original ordinary all-stages and cylindrical compact endpoint fields; no end-jet or state-Fredholm premise is added.

### incomingToOrdinary

Reverse orientation changes which original datum is outer; it does not identify distinct endpoints. Both complete chord maps and u.map survive incoming casts.

Same original ordinary/cylindrical packets as the opposite constructor.

### selectedCompact

The caller's selected outer p is unchanged; the other actual Q.data p i is middle B. No second choice of cylindrical member.

Existing CompactMemberSpectralWeight and CompactMemberRateWeight at the original common delta; selectedCompactEndpointEndJets supplies full jets.

### ordinaryToSelectedIncoming

Actual ordinary/selected outer datum according to orientation; identical incoming brane presentation is transported only in proof fields.

Original ordinary all-stages packet and selected compact spectrum/rate fields.

### selectedIncomingToOrdinary

Same original data and members in the reversed order; both full endpoint paths remain literal.

Same original packet fields as the opposite constructor.

### selectedMoving

Literal Kplus/Kminus, bplus/bminus, neck p0.1, both fixed Hilbert coordinates p0.2, moving lower track, upper brane, selected member p/b, full chords and common delta.

Existing outgoing/incoming EdgeMemberSpectralRateWeight; actual Lagrangian geometry, complete jets and normalized ends are derived. The existing active selector also uses its original RetainedSelectionWindows and SelectedStageParameterRegular.

## Current-main compatibility and exhaustive scope

From the previously reviewed main188 baseline to main74 there are 57 Lean additions; main74 to pinned current main ddf adds 21 more, with no modification of existing Lean files in either segment. All 78 complete source bodies (853,264 bytes) were fetched and independently rehashed to their Git blobs. Four new paths mention the selector or its supplier. NativeCount and RetainedComparison use the unchanged projections/properties; NativeWeight imports the supplier. Only ContinuationIdentityFace.Selected constructs NativeSectionChosen.

The one peer repair fills stateFredholm with exactly the original certificate transfer already present in its following conclusion. The nine native property clauses, full index and surjectivity conclusions are unchanged. The earlier independent complete constructor/import inventory is reused for the unchanged pre-main188 portion; this review checks every subsequent Lean addition.

The complete contribution delta against the merge base has 61 paths (60 additions, one existing Adoption modification), with no conflicts against current main. Applying it and the one peer constructor repair changes exactly 62 paths from current main. All peer bytes outside that exact set remain unchanged. The approved audit/manifest update stays inside the same set. The final union has exactly four more edits over 03fc: NormalizedEnds and Operator inference repairs plus their two provenance documents. No truncated compare file list was used to establish these inventories.

Every original and current blob in the 15-file compact peer inventory was checked: eight modules are repaired and seven remain byte-identical to source 13a8d42. The original source credit remains intact. The global workflow, toolchain, Lake configuration and controllers are unchanged; the dedicated validation workflow is absent from the source candidate.

The explicit scope is **43 fresh roots: 37 implementations and 6 audits**. It requires 38 actual-origin observations over 37 distinct origins, 69 required checks over 66 distinct heads, and the same three complete active definition bodies. The updated audit directly imports all declarations from the indexed constructor module and checks its required theorem. Private/generated declarations remain dynamically inventoried. The recursive axiom policy remains exactly propext, Classical.choice and Quot.sound; this report asserts no passing audit result.

The separate compact-inference review verifies the actual norm-limit criterion and chain-rule arguments against pinned Mathlib. The original background, filters, coefficient maps, zero basepoints, weights and section witnesses remain unchanged. The Operator theorem's source text intentionally gains type ascriptions; its mathematical statement is preserved, rather than claimed text-identical.

## Acceptance boundary

- No successful exact-source fresh compiler or Std3 acceptance is asserted.
- No Fredholmness is asserted for the unrestricted infinite-dimensional Hilbert parameter derivative: the target fixes c and adds only the real neck.
- No equality with an arbitrary independently chosen reference at an arbitrary neck is asserted. The compact API is a joint retained witness, and the moving active selector is attached literally.
- No positive-neck universal surjectivity, numerical Floer/Maslov index identification, IFT/collar or global atlas/count conclusion is added by this action.
- No whole Jain-conjecture unconditionality or paper-level proof completion is asserted.

The complete source/scope, consumer and tree-delta inventories accompany this review. Their Git identities bind the mathematical findings without depending on a truncated compare response.
