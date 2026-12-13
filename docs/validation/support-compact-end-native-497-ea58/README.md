# Recover the compact end strip at the solved length

This continues [Quadradot’s #497](https://github.com/gexahedron/unit-vector-flows-lean/pull/497) at [c6e70fecc](https://github.com/gexahedron/unit-vector-flows-lean/commit/c6e70fecc7ae150646de5400343d87672ce6fed9). In `actual_unmask` the two complex structures already agree on the exterior. Unfolding the principal term permits a direct rewrite and removes a redundant simplification that failed the warnings-as-errors check. This leaves the original statements, manifest and audit intact.

Fix a compact end breaking, its frame family, physical phase test and the correction selected on its tail. The [weak equation](../../../JainFirst/Validation/OriginalCompactEndTailWeak.lean) is evaluated at the real length increment of this very correction. The increment remains present in the coefficient throughout the central slab. Exact end data identify the principal and zeroth terms on its complement. The two exterior germs also give [square-integrable longitudinal velocity](../../../JainFirst/Validation/OriginalCompactEndCentreLongitudinal.lean) on the preglued strip, using the endpoint estimates on the actual brane pair.

[Native recovery](../../../JainFirst/Validation/OriginalCompactEndTailNative.lean) gives smoothness, the full equation at the solved length and finite energy. Both endpoint paths and both boundary conditions are preserved. For all sufficiently late lengths the resulting strip has exactly the chosen readout. Neither a replacement tail nor an extra solution at a nearby length is selected. The measured index, continuity of the path and the weighted cut still require the application to each based homotopy.

## Verification

[Checked source](https://github.com/gexahedron/unit-vector-flows-lean/commit/a183c7cab178c7ff1bb87600fcdbd83643d42bdb) · [contribution manifest](https://github.com/gexahedron/unit-vector-flows-lean/blob/a183c7cab178c7ff1bb87600fcdbd83643d42bdb/ci/lean/contributions/original-compact-end-tail-native-support.json) · [compiler receipts](checked.json) · [all declarations](audit.txt)

Fresh Mac run `1797205196167883000` checked 4 roots with warnings treated as errors. I verified the owned sources at this commit, direct dependencies, fresh outputs, controller and compiler hashes and 51909 inherited digests. The recursive axiom audit includes 42 declarations, 36 of them private. It found only `propext`, `Quot.sound` and `Classical.choice`. The inputs to this result were reviewed against the original geometric statement above.

[Original Linux run 49162672798, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49162672798/attempts/1) and [repaired Linux run 49180141755, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49180141755/attempts/1) were in progress at review. The evidence here uses the completed native replay. This supporting proof leaves `compact-comparisons--based-homotopy-identities` open.
