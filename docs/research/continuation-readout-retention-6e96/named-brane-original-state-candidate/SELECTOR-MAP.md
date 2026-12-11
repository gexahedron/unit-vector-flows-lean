# Same-chart initial selector map

Status: source/API map only. Production is pinned to main `916e927b6bdb9dde0f3dc155eb1594edf171711c`. The existing stronger family drafts are pinned to `f9691f0cf20b22a9636b25900da09c86de7cd0a0`. All full hashes, byte sizes and Git blobs are in PROVENANCE.json.

## Original production factories

`NativeSelectedContinuationRegularityReadoutCompact.exists_actualCompactContinuation_regularChart_withReadoutGeometry` proves all six readout fields on the one actual compact chart. Its original coefficients, radius, state section and native zero homeomorphism are fixed with that chart.

`NativeSelectedContinuationRegularityReadoutMoving.exists_actualMovingContinuation_retainedRegularChart_withReadoutGeometry` retains the analogous original moving family/transport/boundary-track witness.

The production `NativeSelectedContinuationRegularityChartProperty` interface stores
`∃ C, Property C ∧ ∃ x, ...`, including all seven original regularity clauses.
`RetainedNativeChart.exists_localRegularParameters_withChartProperty` keeps C and q.1 in the actual Sard proof.
`residual_nativeRegularAtWithChart_of_retainedCharts` preserves the property through the countable native cover.
The forgetful and mono lemmas retain C,x.

Neither this property nor the original selector forces the final x=0 or C.centreParameter=currentParameter. The original-state theorem 72cb is needed for this reason.

## Exact historical drafts

Seven modules at f969 are under
`docs/research/continuation-readout-retention-6e96/selection-candidate/JainFirst/Pairwise/`:
NativeSelectedContinuationRegularityReadoutBranes, ReadoutCompactCases, ReadoutCompactEnds, ReadoutIncoming, ReadoutCompactSelected, ReadoutOrdinary and ReadoutPaper (each with the full NativeSelectedContinuationRegularity prefix and .lean suffix).

The eighth is
`docs/research/continuation-readout-retention-6e96/moving-selection-candidate/JainFirst/Pairwise/NativeSelectedContinuationRegularityReadoutMovingSelected.lean`.

All eight full immutable files were retrieved and hashed. For the seven selection-directory modules, the byte sizes and Git OIDs also match the immutable directory listing. They remain historical source-only drafts. ReadoutPaper and ReadoutBranes are absent as production paths at main916 (both 404); the original weaker production Paper module remains present. No source file in that historical chain is changed here.

## Nine cases

| PaperContinuation case | Strong predicate | Original physical input route |
| --- | --- | --- |
| ordinary | OrdinaryFamilyRegularWithReadout | ordinaryCompactSpectra_at_retainedWeight for both chords; ordinaryContinuationEndJets; actual graph/stage brane validity. |
| compactPhysical | CompactPhysicalFamilyRegularWithReadout | hCyl physical spectrum clauses; literal physical end jets; Vertex and nativeTraceEndStageBrane. |
| compactFinal | CompactFinalFamilyRegularWithReadout | retainedCompactCylindricalFinalSpectra and actual final end jets; true chordFinalLowerBrane, not the physical lower brane. |
| ordinaryToIncoming | OrdinaryToIncomingFamilyRegularWithReadout | ordinary spectrum plus hCyl incoming spectrum; ordinaryChord_asCompactIncoming; full nativeTraceEndStageBrane_false_eq_nativeStageBrane equality; original forward end-jet clause. |
| incomingToOrdinary | IncomingToOrdinaryFamilyRegularWithReadout | the same exact full-record conversion with the original endpoints and end-jet orientation reversed. |
| selectedCompact | SelectedCompactFamilyRegularWithReadout | original CompactMemberSpectralWeight/rates at the fixed pminus,pplus from the retained packet. |
| ordinaryToSelectedIncoming | OrdinaryToSelectedIncomingFamilyRegularWithReadout | original ordinary spectrum plus selected spectrum/rates at fixed p; same full incoming brane equality. |
| selectedIncomingToOrdinary | SelectedIncomingToOrdinaryFamilyRegularWithReadout | preceding physical input route with original endpoint order reversed. |
| selectedMoving | SelectedMovingFamilyRegularWithReadout | hOutgoing/hIncoming at fixed s,p,b; retainedData_hamiltonian_zero; selectedContinuation_fullEndJets_of_retainedRates; actual moving chart factory. |

The first eight fixed-boundary branches invoke `residual_braneCompactContinuation_regular_withReadoutGeometry`. It explicitly applies property-preserving Sard with `Property C := Nonempty (ChartReadoutGeometry incl C)`, and constructs the original compact chart with geometry before that selection. This is the exact initial g needed by the new named-brane caller.

The moving branch instead supplies its original moving chart factory to the same Sard interface. The already selected member `retainedData hQ W p s b` and its direction/track remain fixed. No family adapter chooses a new generic parameter.

This map concerns native continuation chart selection. It does not erase the independent original ordinary StageRegularity base-cap premise or replace its operator.

## One original generic parameter

The historical ReadoutPaper module defines PaperFamilyRegularWithReadout by those nine cases and proves:
`PaperFamilyRegularWithReadout.toPaperFamilyRegular`,
`residual_paperContinuation_regular_withReadoutGeometry`,
`exists_oneParameter_for_paperContinuations_withReadoutGeometry_mem_open`, and
`exists_oneParameter_for_paperContinuations_withReadoutGeometry_mem_ball`.

The last two use the existing countable common-parameter theorem with the stronger predicates. Original packet weight, problem collection, families, cylindrical members, boundary tracks and prescribed parameter ball are fixed BEFORE choosing one c. Every family is regular at that same c.

The concrete next attachment is:
1. Validate/promote the historical stronger selector chain against current accepted ancestors.
2. Choose c once using its stronger common-parameter theorem.
3. For each original problem/input/output/native solution, obtain the strong witness once.
4. In a fixed-boundary branch, apply the existing original spectral/end-jet suppliers in the table and `exists_namedBraneCompact_directional_regularWitness`. It returns the same C,g,x and ALL original regularity clauses with the actual directional result.
5. Pass these exact witnesses to downstream constructions; forget fields only when a consumer needs fewer.

If a weak C/x was already independently selected, this route proves no equality with it. Such a consumer must receive the original strong witness at initial selection or be accompanied by an explicit equality proof. No retrofit is asserted.

## Remaining work

No new nine-family implementation or common-parameter selector was authored here; the eight pinned historical modules remain pending their own compiler integration. The new named-brane owner provides the general fixed-boundary actual-state attachment and its initial-witness corollary. Case-specific wrappers can now reuse those existing spectra and exact endpoint casts.

The selectedMoving direction still needs its appropriate actual-state directional attachment, preserving the genuine moving lower track and endpoint models. It must not be reduced to this fixed-brane theorem by freezing or replacing the track.

This is a source-retention/integration boundary, not evidence of a mathematical error in the manuscript. No paper change follows from it, and the full owned action remains Open.
