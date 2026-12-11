# Non-author actual-output review: 18 core/geometry owners and complete integration census

Date: 2026-12-09 UTC. Reviewer: `/root/final_contract_review`. I authored none of the Lean implementation or audit code.

## Verdict and scope

**Actual-output mathematical GO for my assigned 18 owners, and GO for the complete transcript's inventory/origin/axiom consistency.** I read all 111 complete emitted public types and 23 emitted definition bodies in this scope, together with all 18 source files and their proofs. No mismatch with the stated phase construction was found. I also independently checked all 265 public-origin bindings, all 57 body bindings and every one of the 1,015 recursive axiom records in the complete integration transcript.

This is deliberately bounded. The original archive's downloaded bytes, all fresh receipts, outputs and input bindings have not yet been independently verified by the queued hosted verifier. This report is ready to bind to the recovered archive's strict transcript by exact byte equality; it does not itself grant final action acceptance.

The disjoint analytic/reference scope is nine owners / 58 heads / five bodies, assigned to `/root/independent_phase_transcript`. The disjoint signed/native/paper/adapter scope is seven owners / 96 heads / 29 bodies, assigned to `/root/independent_signed_phase_review`. This report does not represent their detailed semantic readings as my own. Together the assigned inventories are 34 owners / 265 heads / 57 bodies.

## Independently retrieved original output

Producer: `e781f88e356706c1aa09a6e30b2601e0ef811de2`, source tree `b7c1c42932ac4e74bf2cb0451f228f891ff875f5`; successful run `48425272066`, attempt 1, job `148737072694`.

I fetched the complete original job log again through the GitHub job-log endpoint. Its 2,439,092 UTF-8 bytes, including the original leading byte-order marker, reproduce SHA256:

`444eec402bba39f5ecde89a07081df640a20f3cc5dcd2eab24f469ba433888f3`.

I independently detected two complete audit blocks, each ending at its sole TOTAL row:

| Block | Original job-log lines | Marker rows |
| --- | --- | --- |
| Incremental audit output | 986–2357 | 1,372 |
| Later output following the printed strict audit invocation | 2395–3766 | 1,372 |

Every raw marker record is byte-identical between the two blocks after removing only the timestamp/diagnostic prefix. The canonical stream is each exact `CONTINUATION_PHYSICAL_PHASE_<kind> <JSON>` record followed by LF, in original order; it is 1,039,804 UTF-8 bytes with SHA256:

`4dc5de943756331eb98f8b761e672a06555dc3b8f0d9e4d902ca6fe325c8f83b`.

The later block follows the printed `lean -DwarningAsError=true -j1 -M10000` invocation targeting the run's private strict `EquationIntegrationAudit.olean` and `.ilean` paths. That original-log observation is retained separately from the pending archive-receipt verification; no CI identity or environment was fabricated.

My 134 PUBLIC/CONTRACT records in original order are **181,380 bytes**, SHA256:

`33a202172d12cd4227f8a6ff5dc315e456b8430a8661e4ca87ad4c340b466608`.

My complete 440-record subset, including 288 AXIOMS and 18 ORIGIN rows, is **307,075 bytes**, SHA256:

`4b56fc70a4b4d9868bf71ebdb0e499efde985e2f750d887f99a17806339a21dd`.

## Assigned census and source binding

All modules in this table have prefix `JainFirst.Unconditional.ContinuationPhysicalPhase.`.

| Owner | Complete public types | Definition bodies | Actual-origin declarations |
| --- | ---: | ---: | ---: |
| `CompactAlignment` | 21 | 6 | 43 |
| `CompactContinuity` | 2 | 0 | 6 |
| `CompactTube` | 2 | 0 | 6 |
| `ComparisonContinuity` | 3 | 0 | 3 |
| `ComponentDerivative` | 2 | 0 | 6 |
| `FiniteProbeContinuity` | 4 | 0 | 5 |
| `MovingAlignment` | 30 | 7 | 70 |
| `MovingContinuity` | 5 | 3 | 27 |
| `MovingTube` | 2 | 0 | 23 |
| `NativeContract` | 1 | 1 | 7 |
| `NativeParameterPullback` | 9 | 1 | 11 |
| `NativeProbeContinuity` | 4 | 0 | 12 |
| `Ray` | 2 | 1 | 3 |
| `Readout` | 3 | 1 | 4 |
| `ReferenceCovector` | 5 | 0 | 12 |
| `ReferenceFrame` | 6 | 1 | 13 |
| `RotationAlignment` | 7 | 2 | 31 |
| `SourceProbes` | 3 | 0 | 6 |
| **Total** | **111** | **23** | **288** |

The public kinds are exactly 88 theorems and 23 definitions. I retrieved every source file at e781, computed its UTF-8 SHA256, and separately retrieved it at the original implementation baseline `c0d11667c07b310c17fec24e0b65c2e0e3784730`. **All 18 complete source texts and blobs are identical to that baseline.** This preserves their prior source-review scope without treating old receipts as the new complete run's archive evidence.

| Owner | Producer and c0 Git blob | Source SHA256 |
| --- | --- | --- |
| `CompactAlignment` | `3593bcf67eae7096bf6325a0b75ab03f098d31b1` | `5d33c9742a0b49e398077aac0882389f9088e07d78e5493cd545b98cf168b92f` |
| `CompactContinuity` | `3aad5cbf7ab6d0fa820d53a0d0fec90115e347ad` | `395a2b3c35f6c765164fd8f3f20ca4f1a497a6d5c46fae4e24fbec2f4b96f506` |
| `CompactTube` | `1afa3673fb6dd7eaaa53fa99fe1c75f84d42cf39` | `21a0bb3ff1074a8106eb6dcf5087f46dacda9642374e86964e3415369a11f193` |
| `ComparisonContinuity` | `7b81a2fbe9f290c66dd7f11ef395b1e6190472c1` | `881d019067a29e1725afd54fd790462092b39679af5536293bd502e47e653c62` |
| `ComponentDerivative` | `d5e9e6ae7cfd98608cee2ab1d339dede055d523c` | `650a0df3f7ef731daa269e870b3c727ab17b456b491ee9805e681c62dee910bc` |
| `FiniteProbeContinuity` | `b6870c44390cbdd1f6beb1667c682520078179e8` | `8539948d788fbb63f660a0d009574ae8bdd3d3ebf9e21586ba94c67aaaf6eb67` |
| `MovingAlignment` | `21b2eb1a097ce55dbf777c9618a003d25551a898` | `4fa1e6a3a2071eb6df479c0d98ab0026abe14c5f18f0375381cd34502e3fe1e6` |
| `MovingContinuity` | `3346c037f9c707ab907d880491b8cf6eccf50119` | `b5dea18eb6b78e3bab74fe89a86afb9daddd16b40b5ac67c9531a67bce76383b` |
| `MovingTube` | `fc1bd081ad7c2bc763660ad0d78a46f66aea7716` | `1e865dd9b4e8f7ac5f502ed413b019e81086df36b12adea6560ea9288c74f7af` |
| `NativeContract` | `8753aa43d44b7b71a6d7f75b7fdf4853b8d02cc8` | `e26919fffbf1ba06a4cb9a8d7aa851c0fcbb0824daa724d9ea2957eb98baa373` |
| `NativeParameterPullback` | `8b488e1cfe37ad3087251c86d33ce60765777a77` | `9581b08ec663cdc629c9ff186e3e81482ade2c3dc8674d26639d04767dd76408` |
| `NativeProbeContinuity` | `e590a1fb678cdbfdef0f2bd94aa2cbbea4fa9262` | `b1b77c0e24497bdb3af8368270bd207908614c5c7b20f475098781cc5712439d` |
| `Ray` | `8cfe8de5fbeb5cc74868ec675cf3ac6f2c78abe2` | `da6524e40f3b70c5f4c3744daa1a832b4c6cbcee01618e9a38ff67238ac9e7bc` |
| `Readout` | `40b925ed0280411dca80ae0a634e020595a45efb` | `eec3ce791e025d2b750f5f7e3cf4dc209f5c1f6627446fe8d0b0cef901f2d364` |
| `ReferenceCovector` | `ddd4adf9851b11c55855d3a43321529dee4aa8d2` | `eae21ebabda0ec4ab15b7dc16eadc0b1cd23d186f6b709138cfd4d62f2e1c219` |
| `ReferenceFrame` | `c8dc166e50edf9500ffe66cd766ac954a88dfde0` | `929556419edab2e31c1858a00e2d529613703de6c55459881b96c424b4636104` |
| `RotationAlignment` | `d432fc7d9da46be88fa20b508c7198e9b27d0c1f` | `785866717eb959a7f54bdb4af521b33cf70f2738ff6d3afcbf425c488b25ee6c` |
| `SourceProbes` | `0c6c1d90e61b07398318720fefd168d78999f328` | `7372dfc907e17955111b878f5da4072af17edfc075cc757ac3c0b7cb05efcc9a` |

## Complete inventory, actual origins and recursive axioms

I parsed the full marker records without JSON duplicate keys or unsafe-integer coercion. The required head/owner/kind array and definition-body list were independently read from actual producer audit blob `38e006f9ea72a210ad29a00774e31a11a457f6d1`.

The observed complete block is exactly:

- 265 PUBLIC rows: 188 theorems, 57 definitions, ten inductives and ten constructors.
- 57 CONTRACT rows, each attached to the correct required definition and actual owner.
- 1,015 unique AXIOMS rows: 521 theorems, 464 definitions, ten constructors, ten recursors and ten inductives.
- 34 ORIGIN rows in the exact required owner order, followed by one TOTAL row.

Every required public head is exported, nonprivate, from the declared actual owner, of the expected kind, with its exact type fingerprint matching its origin row. Public types and definition bodies are nonempty and contain no finite-budget omission marker. There are no duplicate head, body or actual-origin names. Every required-public flag matches membership in the complete public inventory. Each owner subtotal and the complete total were recomputed from the declaration rows.

Every recursive axiom set is duplicate-free and contained in exactly the permitted set `{propext, Classical.choice, Quot.sound}`. The full distribution is **292 empty**, **715 full Std3**, and **eight propext-only** sets. My assigned 288 origins have 116 empty, 170 full Std3 and two propext-only sets.

Exported/private are independently reported flags, not a partition. The full census is **704 exported-only + 310 private-only + one both = 1,015**. The one overlap is the generated Readout-origin theorem:

`_private.JainFirst.Unconditional.ContinuationPhysicalPhase.Readout.0.JainFirst.Pairwise.cobordismFixedBoundaryAmbientTube.eq_1`.

It is not required-public and has only Std3 axioms. Thus the recorded 705 exported and 311 private counts are consistent. The unchanged checker and reviewed artifact verifier correctly count those flags separately.

### Actual primary/native coverage

At the producer, primary Audit blob `d55f28b55dc63b84199402ab719f28422d5b1d13` and NativeCoreAudit blob `3521ed1c97e43b40a9fd45e72d15ade3ed9ea69f` have their complete checking tails byte-identical to the integration checker.

Their complete ordered required inventories are exact restrictions of this actual emitted output:

| Inventory | Owners | Public heads | Bodies |
| --- | ---: | ---: | ---: |
| Primary | 33 | 258 | 55 |
| Native core | 12 | 49 | 7 |
| Integration | 34 | 265 | 57 |

This resolves the mathematical inventory part of coverage. It neither claims that a separate primary workflow passed nor invents a separate fresh primary execution requirement. Final coverage still depends on the actual producer source and qualified dependency/input/output/receipt bindings.

## Mathematical reading

### Original derivative and compact probes

`ComponentDerivative` starts with the actual nonstationary autonomous strip and its full Hamiltonian chord endpoints. Positive geometric energy and the actual pointwise density formula force a nonzero longitudinal manifold derivative at an interior point. The supplied physical tangent equivalence preserves that nonzero vector.

`SourceProbes` constructs genuine smooth compact interior functions with zero values on both original boundary edges. Those values lie in the original trace planes, so the resulting states belong to literal `StripW1p δ planes 4`. The original tube's full-value equation realizes any desired model vector. A common positive scale fits every member of a finite family into the exact supplied closed source ball. Transport uses the supplied source equivalence and its inverse only to choose a positive scale; it asserts no uniform inverse bound.

`FiniteProbeContinuity` uses the isometry distance estimate to replace moving probes by their fixed base values, then reconstructs a continuous linear map from a finite basis and continuous rank-one readers. Finite-dimensionality is imposed only on the model fibre E. The original Sobolev source is not assumed finite dimensional.

### Original native C0 and identical gauges

The complete `HasLocalGaugeNativeC0` body retains one positive source-ball radius, an open base neighborhood, the original region inclusion and joint compact-open continuity of the native map after the supplied original source equivalence. There is no phase conclusion or feature-continuity premise in that predicate. Its generic completeness dependency is on model E, supplied by finite-dimensionality in the relevant applications.

`NativeProbeContinuity` proves continuity of full-value readings through the identical G using its original forward fields and physical-value equation. The fixed original inverse chart, with its full-radius source, then reads the aligned values continuously from native C0. The finite compact probes recover operator-norm continuity of the same actual model isometry on the entire supplied neighborhood. No replacement family or gauge is selected.

`NativeParameterPullback` uses the literal parameter preimage and proves that its gauge is exactly the original gauge at the induced parameter. It preserves the existing positive source radius, state source, tube region and native map. `Ray` raises only the lower neck threshold while retaining each neck value.

### Intrinsic physical frame and covector

The complete `referenceTubeAmbientVertical` body is the vertical derivative of the supplied tube under the actual smooth embedding. Its derivative identity recovers the prescribed original inverse frame; injectivity follows from that equivalence and the embedding's immersion.

The frame and covector proofs derive smoothness using a smooth ambient left inverse. They do not assume independent frame regularity. `ReferenceCovector` proves genuine intrinsic CotangentBundle smoothness through the existing cotangent pullback theorem. The scalar interior cutoff gives a smooth physical covector over the whole closed strip, zero off its support, with compact fibrewise support. No tangent-space norm instance or unrelated frame is added.

### Both compact signs and the original full radius

The emitted endpoint definitions are exactly the negative shift `z - (R,0)` and positive shift `z - (-R,0)`, with the original compactified coordinates. The full endpoints, admissible necks and exterior inequalities remain explicit.

The original O3 formulas express the retained frame as the same endpoint matrix times its retained constant orthogonal factor. The factor cancels in the exact relative matrix ratio. One anchor therefore determines the same model isometry throughout the support window without identifying independently selected frame choices across necks.

`CompactTube` uses actual whole-fibre displacement naturality to identify the nonlinear tube maps for every vector in the original radius ball. A derivative-at-zero equality is never substituted for this full-ball identity.

### Both moving directions and all original coordinates

`MovingAlignment` retains the planar complex factor and all sphere factors indexed by `Bool ⊕ D`, including both trace spheres. The reindexing and lifted sphere comparison are isometries for the original product/Pi norm. The planar factor remains the identity.

Both values of the original direction Bool and both breaking signs remain universally quantified. The original taper-clock and planar pullback-center equalities are derived on the exterior plateau. Together with the original full-fibre base-readout law and the exact full-frame comparison, `MovingTube` proves nonlinear tube equality on the entire original radius ball. The tube, gauge, selected T, weight and full endpoint data are retained.

The three expanded `MovingContinuity` local instances are the ordinary inferred/product normed structures. They do not substitute another Sobolev norm.

### Intermediate feature assumptions are visible

The older `ComparisonContinuity`, `CompactContinuity` and `MovingContinuity` helpers explicitly retain their lower-level continuous-feature premises. I did not misreport those hypotheses as absent. The separate native-probe route above proves the needed comparison continuity from original native C0, so those optional helper premises are not silently promoted to the final paper predecessor. The signed/final-contract reviewers cover the actual all-nine assembly of that route.

## Paper correspondence and remaining acceptance boundary

I refreshed the physical-phase passage in manuscript blob `4abf5fbc99229a6d8eac2d6201aad6423053d418`, around lines 2883–2896, and the implementation contract blob `d0d82f00d3e7ab8d5ef5c8dc209876e7912f3baa`. The reviewed mechanisms support the required normalized compact physical covector, fixed tubular inverse, original-source linear reading and continuity through the original parameter/gauge data. No manuscript mismatch was found in this scope. This review does not extend the phase result to a uniform inverse of a Floer derivative or to later correction/translation uniqueness obligations.

The original-artifact verifier must still download and rehash artifact `16346667288`, validate the exact source inventory and all 35 fresh receipts / 210 companions, preserve genuine producer/verifier identities, and expose the complete strict transcript. Its recovered marker stream must equal the exact 1,039,804-byte stream above before this actual-output review is promoted to archive-bound acceptance.

Final mathematical/action acceptance, current-main landing reconciliation and any status transition remain unclaimed. The earlier refreshed PR #134 state was draft/Open at ce64; refresh it again at final landing. While the original equation-continuity prerequisite remains Open, the original phase node remains Open. Primary-only deduction landing and the separately staged concrete selected-family adapter retain their previously reviewed boundary.

## Complete list of public heads personally read

The names below have the common phase namespace prefix. Every named head's entire emitted type was read; every definition among them also had its entire emitted body read.

- **CompactAlignment:** `negativeEndPoint`, `positiveEndPoint`, `negativeEndSquare`, `positiveEndSquare`, `negativeEndPoint_eq_sub`, `positiveEndPoint_eq_sub`, `negativeEndPoint_closed`, `positiveEndPoint_closed`, `rotation_rightFactor_ratio`, `negative_preglue_at_endPoint`, `negative_frame_at_endPoint`, `negative_end_anchor_eq`, `negative_end_frame_ratio`, `negativeEndComparison`, `negative_end_ambient_comparison`, `positive_preglue_at_endPoint`, `positive_frame_at_endPoint`, `positive_end_anchor_eq`, `positive_end_frame_ratio`, `positiveEndComparison`, `positive_end_ambient_comparison`.
- **CompactContinuity:** `continuous_negativeEndComparison`, `continuous_positiveEndComparison`.
- **CompactTube:** `negative_end_tube_comparison`, `positive_end_tube_comparison`.
- **ComparisonContinuity:** `continuous_comparison_of_ambient`, `readout_alignment_derivative`, `continuous_alignment_of_readout_eq`.
- **ComponentDerivative:** `exists_native_longitudinal_ne_zero`, `exists_framed_longitudinal_ne_zero`.
- **FiniteProbeContinuity:** `tendsto_isometry_apply_of_moving_test`, `tendsto_continuousLinearMap_of_basis`, `continuousAt_isometry_of_moving_basis_probes`, `continuousOn_isometry_of_source_ball_probes`.
- **MovingAlignment:** `negative_end_taperedGaugeClock`, `positive_end_taperedGaugeClock`, `movingSphereModel`, `movingFibreReindex`, `movingSphereLift`, `movingSphereLift_planar`, `movingSphereLift_spheres`, `movingAssemble_sphereLift`, `negative_moving_preglue_at_endPoint`, `negative_moving_frame_at_endPoint`, `negative_moving_end_anchor_eq`, `negative_moving_end_frame_ratio`, `negativeMovingSphereComparison`, `negative_moving_sphere_comparison`, `negativeMovingEndComparison`, `negative_moving_end_ambient_comparison`, `negative_moving_pullback_at_endPoint`, `negative_moving_pullback_comparison`, `negative_moving_taper_comparison`, `positive_moving_preglue_at_endPoint`, `positive_moving_frame_at_endPoint`, `positive_moving_end_anchor_eq`, `positive_moving_end_frame_ratio`, `positiveMovingSphereComparison`, `positive_moving_sphere_comparison`, `positiveMovingEndComparison`, `positive_moving_end_ambient_comparison`, `positive_moving_pullback_at_endPoint`, `positive_moving_pullback_comparison`, `positive_moving_taper_comparison`.
- **MovingContinuity:** `movingContinuityBaseNormedGroup`, `movingContinuityBaseNormedSpace`, `movingContinuityFeatureNormedSpace`, `continuous_negativeMovingEndComparison`, `continuous_positiveMovingEndComparison`.
- **MovingTube:** `negative_moving_end_tube_comparison`, `positive_moving_end_tube_comparison`.
- **NativeContract:** `HasLocalGaugeNativeC0`.
- **NativeParameterPullback:** `nativeGaugeParameterInclusion`, `continuous_nativeGaugeParameterInclusion`, `nativeGaugeParameterInclusion_base`, `nativeGaugeParameterInclusion_gauge`, `isOpen_nativeParameterNeighborhood`, `base_mem_nativeParameterNeighborhood`, `nativeParameterPullback_region`, `nativeParameterPullback_continuousOn`, `HasLocalGaugeNativeC0.pullbackParameters`.
- **NativeProbeContinuity:** `continuous_gauged_source_probe`, `continuousOn_aligned_source_probe_of_native`, `continuousAt_alignment_of_local_native`, `continuousOn_alignment_of_native`.
- **Ray:** `neckRayInclusion`, `continuous_neckRayInclusion`.
- **Readout:** `ClockIndependentDisplacementReadout`, `clockIndependentDisplacementReadout_retracted`, `clockIndependentDisplacementReadout_of_base`.
- **ReferenceCovector:** `referenceTubeAmbientLeftInverse_frame`, `referenceTubeAmbientLeftInverse_frame_of_centre`, `contMDiffOn_reference_covector`, `contMDiffOn_cutoff_reference_covector`, `hasCompactSupport_cutoff_reference_covector`.
- **ReferenceFrame:** `referenceTubeAmbientVertical`, `contDiffOn_referenceTubeAmbientVertical`, `referenceTubeAmbientVertical_apply`, `referenceTubeAmbientVertical_injective`, `contDiffOn_reference_longitudinal`, `contDiffOn_shifted_reference_longitudinal`.
- **RotationAlignment:** `norm_rotation_tangentFromModel`, `rotationModelRead`, `rotationModelRead_raw`, `rotationModelComparison`, `rotationModelRead_comparison`, `ambient_rotationModelComparison`, `ambient_rotationModelComparison_of_ratio`.
- **SourceProbes:** `exists_interior_source_probe`, `exists_small_interior_source_probes`, `exists_small_transported_source_probes`.
