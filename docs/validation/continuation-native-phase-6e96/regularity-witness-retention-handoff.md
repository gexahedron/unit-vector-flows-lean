# Continuation regularity: retaining the original geometric witness

## Scope and conclusion

Read-only source investigation by `native_review`, 2026-12-10, pinned to
`66fd24c6e772ed443a11acc99ccca074eee4425a`. No peer-owned source was edited and
no compiler was started for this investigation. This is a handoff about a
formalization interface gap, not a new acceptance or a claim that the sliced
inverse action is closed.

The faithful route is to retain the geometric certificate when the original
charts are constructed, then carry those same chart/state witnesses through
the existing selection proof. The inspected exported contracts retain no
Sard-cover membership that would enrich an arbitrary already exported
`NativeRegularAt` witness or an already chosen weakly certified parameter.

The actual constructors have sufficient finite-readout geometry to derive
bounded changes of frame at each fixed regional smooth state. That
constructor-level fact must not be confused with a theorem about every
arbitrary value of the reduced `RetainedNativeChart` type.

## Exact points where geometry is discarded

| Declaration | Geometry present inside the proof | Returned contract |
| --- | --- | --- |
| `exists_actualCompactContinuation_regularChart` | The same `S, Ψ, L`, compact tube `T`, actual frame and transport, compact finite feature, smooth readout, `hbg`, `hRead`, and radius comparison from `exists_fixedSphereProduct_nativeContinuationSection_withGeometry` | An existential `RetainedNativeChart` and its centre-parameter/map equalities |
| `exists_actualMovingContinuation_retainedRegularChart` | The same physical `S`, raw tube, compact `T`, physical readout, compact feature, true background jet, exact readback, gauge identities and radius comparisons from `exists_planarGauge_nativeContinuationSection_withGeometry` | The same reduced existential shape |

Both proofs already construct the readout explicitly to prove
`core_of_native`. Its use inside that proof does not expose a geometric
readout certificate through the returned record. Several radius/frame facts
are also discarded as `_` when the geometry theorem is destructured. Capture
those facts when populating an enriched record.

Sources: [compact constructor](https://github.com/gexahedron/unit-vector-flows-lean/blob/66fd24c6e772ed443a11acc99ccca074eee4425a/JainFirst/Pairwise/NativeSelectedContinuationRegularityCompact.lean),
[moving constructor](https://github.com/gexahedron/unit-vector-flows-lean/blob/66fd24c6e772ed443a11acc99ccca074eee4425a/JainFirst/Pairwise/NativeSelectedContinuationRegularityMoving.lean),
[reduced chart and regularity records](https://github.com/gexahedron/unit-vector-flows-lean/blob/66fd24c6e772ed443a11acc99ccca074eee4425a/JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean).

## Exact selection chain and the loss of provenance

`RetainedNativeChart.exists_localRegularParameters` is favorable: its internal
`hRegular` constructs the conclusion literally with `⟨C, q.1, ...⟩`. The same
chart and actual represented state are retained; no second chart is selected.
An attached certificate can pass through that line unchanged.

The continuation selection chain is:

1. `RetainedNativeChart.exists_localRegularParameters`.
2. `exists_dense_nativeRegularAt_of_retainedCharts`.
3. `residual_nativeRegularAt_of_retainedCharts`.
4. Actual-family adapters and finite full-chord intersections.
5. `residual_paperContinuation_regular`.
6. `exists_oneParameter_for_paperContinuations_mem_open` and
   `exists_oneParameter_for_paperContinuations_mem_ball`.

For compact families, the central adapter is
`exists_braneCompactContinuation_regularChart`, followed by
`residual_braneCompactContinuation_regular`. For moving families, the exact
adapters are:

- `selectedMoving_retainedRegularChart_of_actualSpectra`;
- `selectedMoving_retainedRegularChart_of_originalPacketWeight`;
- `selectedMoving_residualRegular_of_originalPacketWeight`;
- `selectedMoving_residualAllChords_of_originalPacketWeight`;
- `residual_SelectedMovingFamilyRegular`.

These retain the original families and weight, but their conclusions use the
reduced `NativeRegularAt` predicate. The ordinary, compact physical/final,
incoming, and selected compact wrappers do the same.

The final generic selector `exists_commonRegularParameter_mem_open` calls
`dense_residual_forall hResidual`, uses `exists_mem_open`, and returns only
`∃ a ∈ U, ∀ i, Regular i a`. The paper selector instantiates `Regular` with
`PaperFamilyRegular`. Neither exported conclusion retains membership in a
particular constructed `Good` set, the countable Sard cover, or a rich chart
subfamily.

**Choice boundary:** strengthening a constructor's existential conclusion and
projecting it back to the old proposition does not enrich an earlier
`Classical.choose` of that proposition. Proof irrelevance does not identify a
choice from a different, stronger existential predicate with the old choice.
Likewise, choosing a parameter satisfying the stronger property does not
prove equality to an already fixed parameter certified only by the weaker
property.

Sources: [selection proof](https://github.com/gexahedron/unit-vector-flows-lean/blob/66fd24c6e772ed443a11acc99ccca074eee4425a/JainFirst/Pairwise/NativeSelectedContinuationRegularitySelection.lean),
[global selection](https://github.com/gexahedron/unit-vector-flows-lean/blob/66fd24c6e772ed443a11acc99ccca074eee4425a/JainFirst/Pairwise/NativeSelectedContinuationRegularityGlobal.lean),
[brane adapter](https://github.com/gexahedron/unit-vector-flows-lean/blob/66fd24c6e772ed443a11acc99ccca074eee4425a/JainFirst/Pairwise/NativeSelectedContinuationRegularityBranes.lean),
[moving adapters](https://github.com/gexahedron/unit-vector-flows-lean/blob/66fd24c6e772ed443a11acc99ccca074eee4425a/JainFirst/Pairwise/NativeSelectedContinuationRegularityMovingSelected.lean),
[paper selection](https://github.com/gexahedron/unit-vector-flows-lean/blob/66fd24c6e772ed443a11acc99ccca074eee4425a/JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean).

## Smallest faithful prospective change

Coordinate with the owner of the continuation regularity modules before
editing their record or constructor proofs.

1. Enrich `RetainedNativeChart` with an actual finite-readout certificate for
   its own `tube`: smooth finite readout, compact feature control, true bounded
   feature first jet, exact all-displacement readback, and vertical
   injectivity on the original fibre radius. These are geometric facts to
   prove from the existing construction, not assumptions of desired frame
   bounds.
2. Populate it at the two existing compact/moving structure literals, using
   the same already constructed tube, frame, features, readout, and identities.
   Retain the radius comparisons currently discarded by destructuring.
3. Keep the local construction `⟨C, q.1, ...⟩`. Because `NativeRegularAt`
   already quantifies over `RetainedNativeChart`, an enriched record carries
   the certificate through the same constructed `C,x` and the existing
   full-carrier/family selection proofs.
4. Make the one continuation-parameter selection under that strengthened
   contract before downstream objects depend on it.
5. Apply the strict-margin estimates to the original represented state. Its
   strict regional norm margin gives a compact set inside the original tube
   radius, without shrinking the tube or replacing the state or weight.

This is a prospective strengthening of the original construction and
selection. It is not a retrofit theorem for an already fixed reduced chart
or an already fixed weakly certified parameter. If the old record must remain
unchanged for compatibility, a stronger parallel predicate must instead be
threaded explicitly through the local theorem, full-carrier theorem, family
adapters and paper selector. Merely adding a stronger constructor theorem is
insufficient.

The required physical derivative bound belongs to the represented component
`C.tube.map x`, not merely `C.centre`. The all-solution end-jet hypotheses are
already present at the compact and moving constructor sites; the paper
adapters derive them from the retained original weight.

## Autonomous endpoint interfaces already available

- **Trine:** `TrineSpatialOffCenterRegularity` retains the reference strip,
  transport, literal compact-tube identity, true bounded background jet,
  original injectivity domain, represented coordinate/core, actual-map
  equality and onto derivative. The residual selection already returns this
  richer witness. It is a direct model for continuation retention.
- **Generic autonomous end regularity:** `ActualStripStateRegular` returns a
  `StripSectionChart` with `SectionRealized`. The latter explicitly includes
  two-sided uniform frame norm bounds, actual variation derivatives, tubular
  realization and tangent readbacks. It does not necessarily retain the same
  finite-feature readout, but it retains stronger intrinsic chart control.
- **Selected cylindrical endpoints:** `CrossBlock.LevelRegular` is indexed by
  the supplied `MixedStageCobordismRelativeUniformStripFamily`, including its
  original frame, compact tube, reference section and weighted certificate.
  `Conjugacy.levelRegular_of_actualStripStateRegular` transfers surjectivity to
  that supplied selection at the same strip and weight. This is the existing
  zero-Hamiltonian conjugacy theorem; no extension to a nonzero-Hamiltonian
  continuation equation is claimed here.

Sources: [trine witness](https://github.com/gexahedron/unit-vector-flows-lean/blob/66fd24c6e772ed443a11acc99ccca074eee4425a/JainFirst/Pairwise/TrineSpatialOffCenterRegularity.lean),
[autonomous realized-chart contract](https://github.com/gexahedron/unit-vector-flows-lean/blob/66fd24c6e772ed443a11acc99ccca074eee4425a/JainFirst/NativeInterface/V2/Strips.lean),
[selected cylindrical interface](https://github.com/gexahedron/unit-vector-flows-lean/blob/66fd24c6e772ed443a11acc99ccca074eee4425a/JainFirst/Unconditional/CrossBlock/Interface.lean),
[proved cylindrical transfer](https://github.com/gexahedron/unit-vector-flows-lean/blob/66fd24c6e772ed443a11acc99ccca074eee4425a/JainFirst/Unconditional/CylindricalRegularity/Conjugacy/Main.lean).

## No intrinsic retrofit established

The inspected `SpatialStripTube` fields provide compactified continuity,
strip smoothness and pointwise inverse frames. They do not supply a uniform
frame/inverse norm or first-jet bound. `ContinuationSectionCoefficients`
controls finite residual coefficients but does not identify its background
with a geometric readout jet. Compactified continuity alone does not control
vertical derivatives or their inverses at the ends.

No existing recovery theorem for an arbitrary reduced `C` was found. This is
a source-level missing contract, **not a formal independence claim about all
the axioms of `RetainedNativeChart`**. No replacement-witness assumption,
surjectivity/index upgrade, neck-uniform estimate or full sliced inverse is
asserted by this report.

Sources: [tube fields](https://github.com/gexahedron/unit-vector-flows-lean/blob/66fd24c6e772ed443a11acc99ccca074eee4425a/JainFirst/Floer/V4/PairExistence/SpatialStripTube.lean),
[coefficient record](https://github.com/gexahedron/unit-vector-flows-lean/blob/66fd24c6e772ed443a11acc99ccca074eee4425a/JainFirst/Pairwise/NativeSelectedContinuationFredholmChartData.lean).
