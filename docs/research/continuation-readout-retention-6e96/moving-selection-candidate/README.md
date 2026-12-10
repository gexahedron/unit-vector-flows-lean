# Selected moving regularity with the same readout witness

**UNCOMPILED research source. Independent source review and compiler acceptance are pending.** This additive adapter is confined to the selected moving branch. It does not change production, the selected cylindrical member, a continuation family, an existing weak regularity witness, or the paper's common-parameter selector.

The source is [NativeSelectedContinuationRegularityReadoutMovingSelected.lean](JainFirst/Pairwise/NativeSelectedContinuationRegularityReadoutMovingSelected.lean). Exact source identities and input versions are recorded in [source-provenance.json](source-provenance.json).

## Result exposed to the paper wrapper

The candidate provides:

- `SelectedMovingFamilyRegularWithReadout`;
- `residual_SelectedMovingFamilyRegularWithReadout`;
- `SelectedMovingFamilyRegularWithReadout.toSelectedMovingFamilyRegular`.

The new predicate has the same original family, weight and parameter arguments as production `SelectedMovingFamilyRegular`. For every complete ordered input/output chord pair and every native continuation solution, it returns `NativeRegularAtWithChart` with property

`fun C ↦ Nonempty (ChartReadoutGeometry incl C)`.

The certificate is inside the same existential chart binder as the regularity state. Thus the result has the form

\[
\exists C,\quad \mathrm{ReadoutGeometry}(C)\ \land\
\exists x,\quad
\text{original state-domain, core, map, zero, Fredholm, index and onto facts at }(C,x,c).
\]

It does not pair an old regularity chart with an unrelated rich chart. The forgetful theorem uses `NativeRegularAtWithChart.toNativeRegularAt`, which returns the very same `C,x` and discards only the extra certificate.

The residual theorem takes the original packet weight and the original `edge ∉ s` premise and concludes

\[
\forall^{\mathrm{residual}} c,\quad
\mathrm{SelectedMovingFamilyRegularWithReadout}(K,\delta,c).
\]

There is no common-parameter choice in this adapter.

## Exact data retained

The production selected datum is still

`retainedData hQ W p s b`.

The same `K : NativeCylindricalSelectedComparison.Family ... Datum forward` supplies the continuation family `K.family`. The buffered test window, direction, lower track and upper brane remain those in the production wrapper.

The parameters keep their separate roles:

| Parameter or datum | Role preserved |
| --- | --- |
| `p,b` | The already retained cylindrical member used by `retainedData hQ W p s b`. |
| `s` and `forward` | The original stage and moving comparison direction. |
| `ordinaryAxes,F,aL` | The fixed data entering the original packet weight. |
| `δ` | The original positive packet weight; no smaller weight is selected. |
| `c` | The auxiliary continuation parameter varying in the residual statement, to be chosen once upstream. |
| `input.val, output.val` | The complete original endpoint paths, unchanged by brane-presentation casts. |
| `C,x` | The same retained chart and represented state throughout the stronger regularity witness. |

The actual readout is the physical moving readout supplied by the frozen stronger moving constructor. Its whole original radius and its exact coefficient-background jet remain part of `ChartReadoutGeometry`. The wrapper does not build a replacement tube or transfer properties from an unrelated weak chart.

## The production chain and the minimal strengthening

The implementation follows [NativeSelectedContinuationRegularityMovingSelected.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/feb57f942cde3a9e2825a4074706e3d4eaa96a40/JainFirst/Pairwise/NativeSelectedContinuationRegularityMovingSelected.lean). The explicit input headers of all five corresponding theorem wrappers are unchanged apart from their names.

| Layer | Change |
| --- | --- |
| Actual endpoint spectra to one native chart | The existing brane and chord identifications are kept; the final call is to `exists_actualMovingContinuation_retainedRegularChart_withReadoutGeometry`, and its certificate remains under the same chart existential. |
| Original packet weight to one native chart | The same outgoing/incoming spectra, zero Hamiltonian and all-parameter end jets are derived from the same retained packet and passed to the strengthened actual-spectra adapter. |
| One complete ordered endpoint pair | The local-to-global step uses `residual_nativeRegularAtWithChart_of_retainedCharts` with the literal readout property. |
| All complete ordered endpoint pairs | The existing input/output chord-finiteness theorems are reused to take the same two countable residual conjunctions. |
| Family predicate | `NativeRegularAt` is strengthened to `NativeRegularAtWithChart` with the readout property. |
| Forgetful map | The additional property is discarded without selecting another chart, state, family or parameter. |

### Actual spectra and physical boundary identifications

The generic actual-spectra adapter repeats the original proof's geometric identifications because the old conclusion has already forgotten the readout certificate. It reuses the two existing private helpers through `import all`:

- `equal_lowerBrane_of_equalProfiles`;
- `movingSpectra_congr_braneAndChord`.

The proof keeps the same actual lower and upper embeddings. It identifies the gauge-image branes with the named moving branes, preserves the original chord maps while changing only support-membership proofs, handles both moving directions using the same endpoint-profile identities, and obtains the actual free-region visit from `K.free_region_visit c u`.

Its final call changes only to the previously prepared [stronger moving constructor](https://github.com/gexahedron/unit-vector-flows-lean/blob/feb57f942cde3a9e2825a4074706e3d4eaa96a40/docs/research/continuation-readout-retention-6e96/candidate/JainFirst/Pairwise/NativeSelectedContinuationRegularityReadoutMoving.lean). That constructor builds the readout certificate while it still holds the original `withGeometry` witnesses. There is no inference that an arbitrary chart returned by the weaker production theorem has the certificate.

### Original packet supplies the hypotheses

The selected packet wrapper uses the same existing `hOutgoing` and `hIncoming` fields and

`selectedContinuation_fullEndJets_of_retainedRates hQ W s p b ... K d v`

for every auxiliary parameter `d` and every original native solution `v` with the displayed complete endpoints. The zero-Hamiltonian fact is the original `retainedData_hamiltonian_zero hQ W s p b`.

Thus the final selected-family residual theorem does not assume a new end-jet result, spectral statement, free-region visit, chart cover, regular parameter or geometric readout certificate for an already fixed weak chart. It derives these inputs exactly where the original selected wrapper derives them, then retains the additional constructor output.

### Sard retains the same off-centre state

The [property-preserving Sard candidate](https://github.com/gexahedron/unit-vector-flows-lean/blob/feb57f942cde3a9e2825a4074706e3d4eaa96a40/docs/research/continuation-readout-retention-6e96/candidate/JainFirst/Pairwise/NativeSelectedContinuationRegularityChartProperty.lean) constructs the local regularity witness with the literal original `C` and the represented state obtained in that chart. Its Fredholm and index conclusions concern the state derivative at the actual auxiliary parameter. The readout property depends on that same `C` and survives unchanged.

The resulting state need not be the chart centre. The retained geometry covers the whole original tube radius, so it remains usable at the actual off-centre `x` that the regularity predicate returns.

### All endpoint pairs

The candidate imports, without reproving or modifying,

`selectedMoving_input_chords_finite` and `selectedMoving_output_chords_finite`.

These concern the full original Hamiltonian-chord carriers of the same retained datum and both moving directions. Their finite instances supply the countability used by `eventually_countable_forall`. No endpoint restriction, energy bound or index cutoff is introduced.

## Integration into the one common paper parameter

The production [PaperFamilyRegular wrapper and selector](https://github.com/gexahedron/unit-vector-flows-lean/blob/feb57f942cde3a9e2825a4074706e3d4eaa96a40/JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean) already store the original `K` in each `PaperContinuation` constructor. The selected-moving branch of the prospective stronger wrapper should be:

```lean
| .selectedMoving s _ p b _ K =>
    SelectedMovingFamilyRegularWithReadout hQ W s p b K δ c
```

Its residual branch uses the original argument order:

```lean
| selectedMoving s he p b forward K =>
    exact residual_SelectedMovingFamilyRegularWithReadout
      hQ W s p b ordinaryAxes F aL hWeight he K
```

The other eight branches are being handled separately. Once all nine stronger residual predicates are available, the same generic `exists_commonRegularParameter_mem_open` argument can be applied to the stronger paper predicate. That is one intersection and one choice of `c` for the countable problem collection, in the same prescribed open set or ball. Only afterwards should the forgetful projections provide the original weak paper predicates to unchanged consumers.

The adapter does not invoke the old common selector and then attempt to enrich its chosen parameter. A parameter that was selected only from the old weaker predicate has no automatic readout-retention guarantee. Likewise, an old arbitrary weak chart witness is not the new strong witness merely because both describe the same solution.

No file in this checkpoint defines or changes `PaperFamilyRegularWithReadout` or a common-parameter selection theorem. Root owns that assembly, preventing independent parameter choices across the moving and nonmoving branches.

## Source/API review and remaining work

The source is additive. The geometric brane definitions, endpoint casts, finite carrier theorems and all production family data are reused. One proved local finite-dimensional feature-space instance was added so the retained geometry type can be instantiated explicitly; it is not a new hypothesis.

The five copied theorem input headers were checked for exact text equality after removing the intended declaration-name suffixes. Source scans found no textual `sorry`, `admit`, new `axiom` declaration, `Classical.choose` or common-parameter selection call. These checks support the scope review; they are not elaboration or axiom-audit evidence.

The implementation and both stronger dependencies are still research source. In particular, a compiler must check the same-brane definitional identifications with the stronger dependent conclusion, the private helper imports, finite-dimensional instance synthesis, and elaboration of the retained property in the Sard calls.

This step advances the same-witness selection path for the moving branch. It does not supply the other eight branch wrappers, the final common selection, the splice symbol estimate, the sliced inverse, or a proof of the full paper theorem. No contradiction with the paper was identified in this wrapper audit.

The candidate was prepared and preserved through GitHub while the execution workspace was offline. No compiler, production mutation, contribution-manifest change, controller edit, blueprint change or workflow dispatch was performed.
