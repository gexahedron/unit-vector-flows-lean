# Independent source and original-contract review

Reviewer: the compact-comparison simplification agent, separate from the node-normalization implementation lane. Reviewed on 9 December 2026 against the final minimal implementation and audit based on main `14389c1bebb71335e2ad8bbecb51409c475c9fc8`. This is a source review; fresh compilation and exhaustive audit output remain separate gates.

## Decision

Accept the minimal source as an exact normalization of the stationary attaching node on the existing native preglue, strip quotient, labelled class, coefficient and two-component disc-face building. No arbitrary rerooting, change of marked disc, assumed weighted-norm invariance or gluing theorem is hidden in the public statements.

The source supplies a proposed additional normalization adapter. It does not by itself close an existing Open analytic gluing action or lower the unchanged main Open count.

## Coordinate and quotient checks

`stationaryPreglue_translate_to_node_zero` uses the actual `compactifiedMap`, the same `AttachedDisc`, the same side and the same positive insertion scale. The sign of the translation is correct: evaluating the old node-`node` map at source coordinate `s + node` replaces `sideCoordinate upper node (s + node,t)` with `sideCoordinate upper 0 (s,t)`. Both compactified ends are also checked directly. The private calculation is the node-zero specialization of the attributed existing `DiscClassSurgery.compactifiedMap_lengthShift` proof, avoiding its unrelated ordinary-stage application imports.

The closeness theorem transports a pointwise distance bound by evaluating it at the translated point. It makes no claim that an exponential Sobolev norm is translation invariant. The original radius and scale remain the same.

`translatedStrip_same_point` applies the actual published quotient invariance of `shiftNativeStrip`. The nonstationarity premise is retained exactly where the original strip quotient requires it. The class theorem applies the existing original polygon-class translation identity before any quotient normalization. Both coefficient theorems use the existing native weight-translation theorem; the trine-equator version retains the literal `nativeLabelStrip` conversion. No coefficient specialization or chosen scalar equality is introduced.

## Actual marked face and root check

The building conclusions use `FaceRep f` and `faceParametrized` from the existing `DiscFaceBuildings.Face` carrier. The same `v : FaceRep f` occurs before and after the root flag moves to `referenceFlag`, whose definition is the canonical strip chart at length zero. The disc map and its normalized mark are not reselected.

The producer `discFaceData_reparametrizes` in `DiscFaceBuildings/Independence.lean` constructs its vertex equivalence as `Equiv.refl`, with the root strip translation and the specified disc gauge. This contribution supplies `DiscAutomorphism.refl` on the same disc. Moreover, the conclusion `BuildingReparametrizes` itself explicitly requires `e 0 = 0` in `NativeInterface/V2/Boundary.lean`; root preservation is not merely an informal interpretation of quotient equality.

The same-building theorem uses the one generated reparametrization in the existing building setoid. The final theorem gives literal equality of disc component `1`. Thus the statement retains the actual rooted two-component configuration rather than replacing it with an arbitrary representative of a larger quotient.

No theorem extracts an arbitrary full building into this face carrier. The original analytical producer must still supply the stationary strip with one attached disc and its marked representative. This restriction is correctly stated in both the module and its validation README.

## Audit-source inventory

The final implementation exposes nine public theorems and contains one private coordinate helper. The audit imports the owner with both `public import` and `import all`, checks all nine required heads for the actual module owner, theorem kind and public nonprivate visibility, and rejects duplicate required names. It enumerates every declaration whose origin is the implementation module, including private and generated declarations, and recursively permits only `propext`, `Classical.choice` and `Quot.sound`.

The required-name list does not limit the exhaustive axiom scan. Fresh audit output still needs to confirm the final actual count and all nine exported theorem types. The optional retained-critical-configuration wrapper is outside the checked roots and is not included in this acceptance or inventory.

## Remaining verification

No compiler result is asserted here. Publication must retain the successful fresh implementation and audit receipts, original source/import bindings and complete audit output. If compilation requires a source change, the reviewed source hashes below must be updated after review of that exact change.

## Reviewed source bindings

- `JainFirst/Pairwise/NativeStationaryDiscNodeNormalization.lean`: SHA256 `1c9e22c44d25241330e7d3b3f113bb6b5f1e3af0fe631dc465bb4d3502731fd7`.
- `JainFirst/Pairwise/NativeStationaryDiscNodeNormalizationAudit.lean`: SHA256 `3ca2e8db9af9b9e6bf9f0d86a66ba5365aac7c5ffc4efa42eed7204f0bdc1a62`.
