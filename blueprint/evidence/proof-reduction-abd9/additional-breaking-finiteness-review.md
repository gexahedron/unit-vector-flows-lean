# Additional continuation breaking-carrier finiteness reduction

**Verdict: PASS as a separate, unintegrated net-one action elimination.** This source and contract review does not alter the queued thirteen-cut publication, change any graph/status, or claim a fresh Lean compilation. Independent reviewer `/root/proof_elimination` has also accepted the exact original scope and source fit.

Reviewed immutable main: `95d1e5e249c084461e946c0e86252306ee8b9422`. Its active graph is byte-identical to reviewed `21ca3137619885117cfc1190e93abbbeec0471dd` (milestones Git blob `ae7d95d4cfda1dae6df55b04a857915ecfef56ab`). PR190's native-continuity work and the separately claimed generic escape/arc actions are excluded.

## Exact original action

ID: `continuation-maps--breaking-carrier-finite`; status: Open.

Statement, unchanged:

> For every required continuation problem and every pair of full chords x, y, the set of allowed breakings of the index-one fibre of K from x to y — pairs of an index-zero native K-strip and an isolated translation class of nonstationary strips of an end datum, matched at a chord — is finite.

Assumptions, unchanged:

> Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage.

The referenced end-window contract fixes only the finite selected comparison problems actually used in the proof: required regular ordinary endpoints and their exact final-time transports, the used selected compact endpoints Q(p*), and moving endpoints A*_s. It retains selected K, the original common weight, full chord paths, actual branes/tracks and coefficient characters. Arbitrary seed constructors with unselected or unregular endpoints are not added to that scope.

All six original prerequisites are retained and recursively expanded through the already reviewed thirteen deductions:

- `continuation-maps--finite-counts`
- `strip-compactness`
- `end-blocks`
- `ordinary-stage-data--chord-finiteness`
- `cylindrical-test-curves--member-chords-finite`
- `cylindrical-test-curves--compact-end-chords-finite`

## Literal full carrier and orientation

Fix the same selected K, its positive/input endpoint datum P_+, its negative/output endpoint datum P_-, full input chord x of P_+, and full output chord y of P_-. Write M0_K(a,b) for the ENTIRE original native index-zero K fibre with input a and output b. Write I_P(a,b) for the original isolated nonstationary autonomous translation classes. Then the original two tagged types are

```text
B_minus(x,y) = Σ z : Chords(P_minus), M0_K(x,z) × I_Pminus(z,y)
B_plus (x,y) = Σ z : Chords(P_plus),  I_Pplus(x,z) × M0_K(z,y)
B_K(x,y)    = B_minus(x,y) ⊕ B_plus(x,y).
```

The negative tag retains the ordered components (w,[u]); the positive tag retains ([u],w). Both tags remain even when some underlying data coincide. The complete middle chord is retained, not replaced by an endpoint value. There is no deduplication, degree/energy cutoff, selected finite subcarrier, or replacement finite model.

`ContinuationBreakingPreglue.BreakingPreglues` in `JainFirst/Unconditional/ContinuationBreakingPreglue/ClassesMoving.lean` uses exactly these orders: a negative pair has w : K(input,x) and u : P_-(x,y); a positive pair has u : P_+(y,x) and w : K(x,output). `JainFirst/Floer/IsolatedStripCore.lean` defines `SplitProduct.IsolatedStrip` as isolated points of the unchanged native NONSTATIONARY strip-translation quotient.

No dedicated aggregate AllowedBreaking/BreakingCarrier declaration was found in the bounded source search. The action itself specifies its set as the two kinds of matched pairs above. The displayed dependent sums are literal field packaging of that set. If a consumer encodes it as a structure or allowed subset, the map recording its tag, complete middle chord, K strip and autonomous quotient class is injective by those same fields and proof irrelevance. This does not require a new geometric equivalence or a choice of representatives.

## Existing finiteness and all endpoint cases

1. The original `continuation-maps--finite-counts` contract supplies Finite for every full rectangular M0_K(a,b). Its already reviewed thirteen-cut deduction retains actual compactness, native chart coverage and regular isolation. The square fixed-label helper `NativeContinuationCountColumns.indexZeroContinuation_finite`, with its nonpositive-energy premise, is NOT used.

2. `JainFirst.Pairwise.NativeSelectedStageCompactness.originalPacket_retainedRegular_allStage_isolated_finite` in `NativeSelectedStageCompactnessAllStages.lean` gives Finite(IsolatedStrip input output) for the same P, weight, retained regularity and original packet at every stage, explicitly including the empty stage and all complete ordered pairs.

3. `selectedStageIsolatedFinite_all` in `JainFirst/Unconditional/CylindricalEndBlocks/IsolatedBridge.lean` gives the corresponding full carriers for both selected cylindrical profiles and every isolated compact end. Its hypotheses are the already retained SelectedStageParameterRegular and SelectedStageRigidFinite witnesses from `end-blocks`; no new selection is made. It includes self pairs and incoming cross pairs. Its input/output/end predicates are transported by the already proved `retainedData_outgoing_isolated_iff_indexOne`, `retainedData_incoming_isolated_iff_indexOne`, `outgoingEnd_isolated_iff_endIndexOne`, and `incomingEnd_isolated_iff_endIndexOne` in that existing theorem.

4. The three original chord-finiteness prerequisites supply the FULL intermediate chord types for ordinary, cylindrical and compact endpoints. Ordinary `ChordFiniteness.lean` covers base, height and final stages; `CylindricalAlignedMembers/Chords.lean` has `retainedData_outgoing_chords_finite` and `retainedData_incoming_chords_finite` for the same retained members. These are existing suppliers, not new analytic premises.

5. Exact final-time-frame endpoints require no missing adapter. `JainFirst.Floer.V4.chordFinalFrameChordEquiv` in `HamiltonianImageStripData.lean` is an equivalence of the actual full chord types. `chordFinalFrameIsolatedHomeomorph` and `chordFinalFrame_finite_isolated_iff` in `HamiltonianImageStripCarriers.lean` transport the actual isolated carriers. That file explicitly preserves and reflects nonstationarity, the original translation relation and native quotient representatives. The symplectic form, compact product target and original Hamiltonian are the existing endpoint data. This is only the exact prescribed final-frame transport; no independently selected Hamiltonian or endpoint is substituted.

Each product factor is therefore finite for the same fixed middle chord; each dependent sum is finite because its whole middle-chord type is finite; their tagged sum is finite. This is a direct application of the pinned Mathlib instances below. It proves the complete original statement without an additional hypothesis.

## Exact generic APIs and implementation status

Mathlib revision: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

- `Mathlib/Basic/Finite/Prod.lean`, namespace Finite: `[Finite α] [Finite β] : Finite (α × β)`.
- `Mathlib/Basic/Finite/Sigma.lean`, namespace Finite: `[Finite α] [∀ a, Finite (β a)] : Finite (Σ a, β a)`.
- `Mathlib/Basic/Finite/Sum.lean`, namespace Finite: `[Finite α] [Finite β] : Finite (α ⊕ β)`.

After installing the existing supplied factor instances on these literal types, the finite-carrier conclusion is `by infer_instance`; a structure encoding uses its injective field projection and `Finite.of_injective`. No new standalone mathematical lemma is required. No such term or selected application was freshly compiled in this review. This is a proposed elimination of repeated proof work using existing exact library instances, not a new proved-node promotion.

No new selected witness is introduced. A Finite proof is proof-irrelevant; if a consumer requires Fintype, `Fintype.ofFinite` enumerates the very same carrier. It does not choose a new K, middle chord carrier, phase, autonomous representative, state, frame, regular member, or recovery family.

## Consumer substitution and honest ledger

The four pre-thirteen direct consumers are:

- `continuation-maps--one-dimensional-compactification`
- `continuation-maps--breaking-sliced-inverse`
- `continuation-maps--breaking-coherent-corrections`
- `continuation-maps--breaking-collar`

The last is already retired by the thirteen-cut proposal. Three ORIGINAL consumers therefore survive. With the existing helper's local transitive reduction, only sliced-inverse and coherent-corrections retain a DIRECT pointer to breaking-carrier-finite; one-dimensional-compactification retains it transitively. The original six needs must be recursively substituted wherever the surviving pointer occurs, preserving all surviving ancestor sets modulo this one removed ID.

Proposed additional ledger: one distinct Open action removed, zero new actions, zero promoted statuses, zero new conditional redirects or geometric adapters. On the unchanged reviewed graph, the thirteen-cut target has 735 actions / 610 Proved / 115 Open / 10 Conditional; adding only this follow-up would have 734 / 610 / 114 / 10. No integration or realized count improvement is claimed here.

No second homotopy-carrier action is counted. `continuation-homotopies--homotopy-count-finiteness` is already one of the thirteen cuts. Finite composition/end-breaking products are already subarguments of existing deductions, not another distinct Open carrier action.

## Immutable source receipts

Project files below were fetched at exact main95d; SHA256 values bind the UTF-8 contents.

| Source | SHA256 |
| --- | --- |
| `JainFirst/Pairwise/NativeSelectedStageCompactnessAllStages.lean` | `a15e151f6ccfcb707cc0648f813848502a138fe051778c201cee8ff026700980` |
| `JainFirst/Unconditional/CylindricalEndBlocks/IsolatedBridge.lean` | `f152d6663c34c0252496b3f8134444585f7783405d0fccab5331217ed8950e17` |
| `JainFirst/Pairwise/HamiltonianImageStripCarriers.lean` | `112d0d7e4242f7617f273474248a06bc2de27e5db4412c3cea79f7dd4a6e9973` |
| `JainFirst/Pairwise/HamiltonianImageStripData.lean` | `6f819dedef9439f1e92c68a53c08b99cd1122132609be26b20eaf552a9d374c9` |
| `JainFirst/Unconditional/ContinuationBreakingPreglue/ClassesMoving.lean` | `3dd07d5cd0ee924f6017301c9aa3e68cb1dd60ea385c985077a79380595183ba` |
| `JainFirst/Floer/IsolatedStripCore.lean` | `86d4f9ffeb11865ed4cd5f75ba71b36794a299bd2c6322413dc8c3373b1b31f0` |
| Pinned Mathlib `Basic/Finite/Prod.lean` | `46b21fbd6c4daffb652b18eb674d8c1bf3bd6b3f812afb4ae45726a8a19f47ec` |
| Pinned Mathlib `Basic/Finite/Sigma.lean` | `f0071111c6785454dd43d76ddc2978411aabbe435c0dfeaacb446b98b34f03f3` |
| Pinned Mathlib `Basic/Finite/Sum.lean` | `6eecf9d105e152aeba30f9b1690f33d9fb9a47016debe99b41754f28a49ef85b` |
