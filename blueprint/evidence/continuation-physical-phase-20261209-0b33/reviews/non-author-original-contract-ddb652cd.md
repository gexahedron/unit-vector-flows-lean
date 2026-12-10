# Independent non-author original-contract review

Action: `continuation-maps--breaking-phase-slice`.
Reviewer: `/root/final_contract_review`, a fresh review agent who authored none of the 33 phase implementation modules, the equation adapter, the manuscript, or the audit gates.
Date: 2026-12-09.

## Verdict and evidence boundary

**Bounded source-level GO** for the complete phase construction on a supplied original retained family, and for the six-head adapter on the exact current equation-continuity selector. I found no missing analytic premise, original-region/radius weakening, finite-dimensional Sobolev assumption, sign error, or silent family/gauge replacement in the inspected source chain. This is not compiler acceptance, an elaborated-public-type review, an exhaustive executed axiom audit, or authorization to mark the original action Formalized.

The complete 33-root phase build and selected-predecessor integration still require their exact-source fresh-root, public-type, expanded-definition, actual-origin, recursive-Std3, and artifact reviews. I ran no compiler, build, cache operation, or runtime mutation. The native-core and six additional root successes described in the handoff are separate evidence; I did not independently re-review their receipt/log artifacts in this mathematical review. No result here upgrades those partial successes to complete action acceptance.

## Exact source scope

- Read `AGENTS.md` first, blob `e33ee367a5dbb13ec8ec204b929b24eaa7781808`.
- Inspected all 33 phase implementation modules at primary `ddb652cdadd14b07650a091748126eff043b0f8d`; their individual blobs are listed below. I independently compared directory inventories and found all 35 Lean files there (33 implementation roots plus the two audits) byte-identical by blob SHA to `c0d11667c07b310c17fec24e0b65c2e0e3784730`.
- Read the original action and predecessor/preglue records in [blueprint/milestones.json](https://github.com/gexahedron/unit-vector-flows-lean/blob/ddb652cdadd14b07650a091748126eff043b0f8d/blueprint/milestones.json), blob `d09e52b40ba3713879d012c8d8a6a6c693e77dd5`, rather than treating the new CONTRACT as the original specification.
- Read [CONTRACT.md](https://github.com/gexahedron/unit-vector-flows-lean/blob/ddb652cdadd14b07650a091748126eff043b0f8d/JainFirst/Unconditional/ContinuationPhysicalPhase/CONTRACT.md), blob `07f9d41a538b3021b92ef918a0edda08e7530559`.
- Read the original physical-phase passage and surrounding argument in [s2_flows_bridgeless_graphs.tex](https://github.com/gexahedron/unit-vector-flows-lean/blob/ddb652cdadd14b07650a091748126eff043b0f8d/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex), blob `4abf5fbc99229a6d8eac2d6201aad6423053d418`, especially the passage beginning with a fixed nonstationary strip and the normalized compact covector around lines 2883–2896.
- Inspected the original `RetainedPaperFrames` definition in [ContinuationBreakingFrames/Paper.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/ddb652cdadd14b07650a091748126eff043b0f8d/JainFirst/Unconditional/ContinuationBreakingFrames/Paper.lean), blob `5b2d9d525e23d3d859a6edb6670f1976721ee3f6`, including all nine exact branch types and the older selector.
- Independently read the actual upstream [ContinuationEquationContinuity/Retained.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/ce64be11f681e2d7f4a14d503af8c8fc723df174/JainFirst/Unconditional/ContinuationEquationContinuity/Retained.lean), blob `74fdbf123e5975453b7855bc33289a45bd100019`, and `HasLocalGaugeNativeC1` in [EquationNativeContinuity.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/ce64be11f681e2d7f4a14d503af8c8fc723df174/JainFirst/Unconditional/ContinuationEquationContinuity/EquationNativeContinuity.lean), blob `cbbdb5be18a770d2f86701d0a8ab033bbbb36641`, at predecessor `ce64be11f681e2d7f4a14d503af8c8fc723df174`.
- Read the actual [EquationPredecessor.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/eac6407bcc72539ba756e1b732ae1a17e6879c45/JainFirst/Unconditional/ContinuationPhysicalPhase/EquationPredecessor.lean), blob `2da594edb47a847e1867bd9056c43813343e8e32`, and verified that this is the file selected by integration head `eac6407bcc72539ba756e1b732ae1a17e6879c45`. This review covers its six existing declarations, not later additions.

## Original paper and action correspondence

The manuscript chooses a smooth compactly supported physical covector along the actual nonstationary autonomous strip, normalizes its integral against the true longitudinal derivative to one, and uses the physical tubular inverse on that compact support to define the phase near the original map. The original blueprint action adds the exact continuation requirements: one fixed physical phase, every later neck, every state of the retained coordinate region, a nonzero continuous-linear functional on its source, a closed codimension-one kernel, and dual-norm continuity through the equation's own gauges.

The inspected final `OriginalPhysicalPhaseSlice` expresses these objects explicitly. Its `reference` is a tube of the supplied `T` at one fixed neck. Its smoothness field targets `CotangentBundle I M`, its normalization uses `mfderiv` of the original `stripMap u.map`, its functional has literal domain `StripW1p δ (planes ...) 4`, and `whole_region_pullback` quantifies over every state in the original `T.region`. `native_gauges` and `same_gauge_continuity` concern that same supplied family. No `phase` conclusion or feature-continuity conclusion appears in the predecessor predicate.

The restriction `u.Nonstationary` matches the allowed breaking and the paper passage. The broader preglue producer deliberately allows every matched pair, including stationary end strips; its original record explicitly says that consumers carry nonstationarity, isolation and index hypotheses. The phase construction uses nonstationarity and does not misrepresent the broader preglue API as guaranteeing it.

## Mathematical construction checked

### One fixed normalized intrinsic physical covector

`ComponentDerivative.exists_native_longitudinal_ne_zero` derives an interior nonzero longitudinal derivative from the actual strip's positive geometric energy. It does not assume a weighted translation vector, a Fredholm index, regularity, or a phase normalization. `ReferenceComponentTest` chooses a bounded interior window containing that point before choosing the reference neck.

`CompactReference` and `MovingReference` take `R₀ = max T.start (2 * (B + 1))`. The original beyond-splice identities then identify the zero section of the actual retained reference tube with the original autonomous strip throughout that fixed window. The chart comes from the actual augmented tube; the original `exists_augmentedTubeChart` proof uses injectivity and the invertible vertical derivative on `openStrip × ball 0 S.radius`. It supplies that entire source, not a smaller inverse-function ball. Each signed constructor proves its radius equal to the original coefficient radius.

`ReferenceFrame` recovers the prescribed original model-frame reader using a smooth left inverse of its actual ambient vertical derivative. `ReferenceCovector` then proves smoothness as an intrinsic cotangent-bundle section, using the original physical centre equality. The cutoff extends the same section by zero outside its interior support. `ReferenceComponentTest` normalizes this very test against the actual derivative. `ReferencePhase` retains the same chart, cutoff, model covector and physical covector at all later necks; compact support and integral normalization are proved for this same value.

The phase domain and phase are the existing physical inverse-chart integral over the fixed compact support. I also read `NativeTrinePhysicalPhaseSlicesPhysical.lean`, blob `b6d8e93ccbb2e983a3d3f9f8ffb663de57d804cb`: the domain is open, the integral is continuous there, and `continuous_shiftedPhysicalMap` transfers from the native compactified-map topology. The phase contains the original component and vanishes on it.

### Exact pullback on the entire original region

`CompactAlignment` cancels each original constant orthogonal factor in the relative frame matrices. `RotationAlignment` propagates one anchor comparison across the whole component window. `MovingAlignment` performs the same construction for the two trace spheres and all original dart coordinates, preserving the complex planar factor and the original product norm. Its taper formulas retain the direction-dependent values for both values of `forward`.

`CompactTube` and `MovingTube` use equality of physical centres and ambient displacements together with the original readout's full-fibre naturality. They prove equality of the nonlinear tubes for every vector in the full original common ball. Equality of derivatives at zero is not substituted for this nonlinear equality. `Readout.clockIndependentDisplacementReadout_of_base` converts the actual compact base-readout law without changing the readout.

`PhysicalPullback` applies the fixed inverse chart to every regional state's true full-value reader; its value is in the original fibre ball by the original tube contract. The original radius equality and isometry norm identity put its aligned value in the entire reference chart source. The same inverse and change of integration variable yield the exact scalar functional, with no small-correction hypothesis.

The signs agree with the original action. `shiftedPhysicalMap a m` evaluates `stripMap m` at `z - (a, 0)`. Negative phases use `a = R`, hence physical evaluation at `z - (R, 0)`; positive phases use `a = -R`, hence evaluation at `z + (R, 0)`. All four signed compact/moving constructors preserve this convention.

### Literal weighted source, nonzero functional and codimension one

`LinearSlice` works on arbitrary original trace planes in the unchanged `StripW1p δ planes 4`. I inspected the imported compact-state separation proof in `NativeTrinePhysicalPhaseSlicesIndependence.lean`, blob `2ee404f6a1946271d5298ccaee8199f9573fcc39`: it uses a translated smooth compact interior cutoff and an inverse fibre equivalence, has zero traces at both edges, and enters the true weighted source through `mem_stripW1p_of_hasCompactSupport`.

That source state makes the scalar functional positive. Rescaling gives a continuous-linear right inverse of the scalar functional, hence surjectivity and nonzeroness. Closedness is `L.isClosed_ker`; the quotient is identified with the real line by the surjective linear map, giving finrank one. No finite-dimensionality of the Sobolev source is used. The finite-dimensional assumptions elsewhere concern the physical model fibre/ambient embedding or a finite fibre basis.

The right inverse here is an inverse for a real-valued phase functional. There is no uniform-in-neck bound and no inverse, transversality, or kernel-dimension conclusion for the Floer derivative.

### Native C0 probes and dual operator norm through the same gauge

`SourceProbes` constructs actual compact smooth interior source states realizing arbitrary finite prescribed fibre values at an interior point. One strictly positive common scale puts these finitely many states in the exact supplied positive source ball. At an arbitrary point of a gauge neighborhood, `exists_small_transported_source_probes` pulls them back using that very source equivalence; its inverse operator norm controls only the scale. It changes neither ball nor norm nor trace planes.

`FiniteProbeContinuity` uses the isometry bound to recover continuity on fixed fibre vectors from continuous moving probes and their continuous images. A finite basis reconstructs the continuous linear map as a finite sum of rank-one readers, proving operator-norm continuity. The basis is in the finite-dimensional model fibre, never in the infinite-dimensional source.

`NativeProbeContinuity.continuous_gauged_source_probe` uses the actual gauge's continuous forward field and the public full-value identity. The native compactified-map C0 clause, a fixed physical inverse chart, and the actual whole-ball tube comparison make the aligned probe values continuous. The finite probes therefore recover continuity of the given actual alignment on the whole supplied native C0 neighborhood, without `hFeatures` or assumed alignment continuity.

`CompactNativeContinuity` and `MovingNativeContinuity` instantiate this argument for both signs; moving `forward` remains arbitrary. Their output keeps the same supplied gauge, positive radius, neighborhood, ball-to-region inclusion and native-map continuity. `NativeParameterPullback` uses literal `G.pullbackParameters`, the canonical inclusion of the later neck ray, the same source radius, and the preimage of the original neighborhood. It never selects a replacement gauge.

`DualContinuity` varies the translated compact test in the conjugate L^(4/3) space, composes its model covector with the actual fibre alignment, and pairs it with the unchanged weighted raw L4 reader. The conclusion is continuity in the normed continuous-linear-map space. Composition with `G.continuous_sourceEquiv_reader` yields dual-norm continuity on the original base source. It does not claim operator-norm continuity of translation on the primal Sobolev unit ball.

The old feature-based helpers remain exported, with their explicit `hFeatures` hypotheses. The complete `PaperPhaseContract` construction uses the native-C0 route instead. Their continued presence is not a hidden extra premise of the final paper-facing theorem.

## All nine original retained cases

`PaperPhysicalReferences`, `PaperPhasePredecessor`, `PaperPhaseContract`, their constructors, and the actual equation adapter all branch on the original `PaperContinuation` with the following exact cases. Each branch quantifies over every stored family member and both matched breaking signs; the autonomous component is only additionally required to be nonstationary.

| Original constructor | Retained family |
| --- | --- |
| `ordinary` | Compact |
| `compactPhysical` | Compact |
| `compactFinal` | Compact |
| `ordinaryToIncoming` | Compact |
| `incomingToOrdinary` | Compact |
| `selectedCompact` | Compact |
| `ordinaryToSelectedIncoming` | Compact |
| `selectedIncomingToOrdinary` | Compact |
| `selectedMoving` | Moving, with the original arbitrary `forward` |

I compared these branches with the actual original `RetainedPaperFrames` definition. The parameters retain the original continuation datum, all full Hamiltonian chords, boundary tracks/branes, end data, chord-flow coordinates and weight. The phase construction receives `T` as an argument and selects only reference-phase data inside it.

## Actual predecessor adapter and the selector boundary

The current upstream `HasLocalGaugeNativeC1` is the conjunction of background continuity, offset continuity, and the local witness containing radius, neighborhood, regional inclusion, smoothness/C1, and native-map C0. The adapter correctly projects `h.2.2`, retaining its same `ρ`, `N`, gauge and C0 clause. The compact adapter transfers the retained base naturality law with the existing conversion; the moving law is literal. The all-nine adapter transports certificates pointwise and does not construct replacement frames.

The final two adapter declarations target exactly `continuousRetainedPaperFrames ...` at predecessor `ce64be11f681e2d7f4a14d503af8c8fc723df174`, using its own `continuousRetainedPaperFrames_continuous` certificate. The strengthened existential chooses family and readout/continuity certificates together. There is no assertion that this selected value equals a value selected earlier from a weaker predicate.

This leaves an explicit downstream integration obligation: a consumer fixed to the older independent `retainedPaperFrames` selector cannot silently use a theorem about `continuousRetainedPaperFrames`. It must be instantiated on the same supplied `T` or receive an explicit same-witness attachment. The parent reported a planned additive boundary-trace witness on the exact new selector; that proposed addition is outside this review's six-head adapter pin and requires its own inspection and enlarged integration audit. This is a scope boundary, not a defect in the universal phase construction or the inspected six-head adapter.

## Audit source and pending acceptance

I inspected the audit source and counted its explicit required inventories: primary `Audit.lean` blob `7a0b4583cc1e1f7b5b39a18e08b5c11def69d88f` has 33 owners, 257 required heads (55 definitions, 182 theorems, 10 inductives and 10 constructors), with all 55 definition bodies requested; `NativeCoreAudit.lean` blob `3521ed1c97e43b40a9fd45e72d15ade3ed9ea69f` has 12 owners, 49 heads and 7 expanded definitions; the inspected six-head integration audit blob `c883a7d04c4c77bd67bbf32eb033cb4028b0cba3` has 34 owners, 263 heads and 56 expanded definitions. The three explicitly named local instances in `MovingContinuity` are included. A comment/string-aware textual scan of the 33 implementation files found no `sorry`, `admit`, `axiom`, or `unsafe` tokens. These are source observations, not substitutes for elaborated origin/type/axiom records.

The remaining acceptance boundary is concrete: complete fresh compilation and exhaustive full-origin audit, review of the rendered types and definition bodies at the selected source, exact artifact/receipt validation, and review of any later adapter extension and its updated inventory. The original action remains Open while those obligations are pending.

## Implementation blob inventory

All paths below are under `JainFirst/Unconditional/ContinuationPhysicalPhase/` at primary `ddb652cdadd14b07650a091748126eff043b0f8d`.

| File | Git blob |
| --- | --- |
| `CompactAlignment.lean` | `3593bcf67eae7096bf6325a0b75ab03f098d31b1` |
| `CompactContinuity.lean` | `3aad5cbf7ab6d0fa820d53a0d0fec90115e347ad` |
| `CompactNativeContinuity.lean` | `23c51bca8d04ed3657701a6f0ac5c10a2471151b` |
| `CompactPhase.lean` | `6f6e023c978089b07621a9c61bab37d20a30d1d4` |
| `CompactReference.lean` | `83018c21904d67b8bcdf776cb0e5eca5474ac12c` |
| `CompactTube.lean` | `1afa3673fb6dd7eaaa53fa99fe1c75f84d42cf39` |
| `ComparisonContinuity.lean` | `7b81a2fbe9f290c66dd7f11ef395b1e6190472c1` |
| `ComponentDerivative.lean` | `d5e9e6ae7cfd98608cee2ab1d339dede055d523c` |
| `ComponentTest.lean` | `c03b8395e98c0a918d4f4309407523b9de554a67` |
| `DualContinuity.lean` | `6ba2f6d0e9575f2d558e1822bb000e88491d4b8c` |
| `FiniteProbeContinuity.lean` | `b6870c44390cbdd1f6beb1667c682520078179e8` |
| `LinearSlice.lean` | `8f32cb2084585e05cab456215cc3cb4dce87d511` |
| `MovingAlignment.lean` | `21b2eb1a097ce55dbf777c9618a003d25551a898` |
| `MovingContinuity.lean` | `3346c037f9c707ab907d880491b8cf6eccf50119` |
| `MovingNativeContinuity.lean` | `9d869727fc58e2ba9c48b094969036ba3bdb91e4` |
| `MovingPhase.lean` | `8a32c3123a25c89637c0d1188d00464c5448f905` |
| `MovingReference.lean` | `7e49abc1a058ad7cb2cd21c35f36fb2812c131e9` |
| `MovingTube.lean` | `fc1bd081ad7c2bc763660ad0d78a46f66aea7716` |
| `NativeContract.lean` | `8753aa43d44b7b71a6d7f75b7fdf4853b8d02cc8` |
| `NativeParameterPullback.lean` | `8b488e1cfe37ad3087251c86d33ce60765777a77` |
| `NativePhaseContinuity.lean` | `c210a7ce0333bb8c7c32351c2b8651b7004e32ac` |
| `NativeProbeContinuity.lean` | `e590a1fb678cdbfdef0f2bd94aa2cbbea4fa9262` |
| `PaperPhaseContract.lean` | `d215c034ddb5a9876a06c9e3209d10e2d32979ff` |
| `PaperReferences.lean` | `fe01e80745041fb290bda24cd3c9f73acac4c663` |
| `PhysicalPullback.lean` | `86d33391d10f56cd28ec0b9ea764307921000b10` |
| `Ray.lean` | `8cfe8de5fbeb5cc74868ec675cf3ac6f2c78abe2` |
| `Readout.lean` | `40b925ed0280411dca80ae0a634e020595a45efb` |
| `ReferenceComponentTest.lean` | `83c0e826ddfabefd47c401c492c49d4fc3b4672f` |
| `ReferenceCovector.lean` | `ddd4adf9851b11c55855d3a43321529dee4aa8d2` |
| `ReferenceFrame.lean` | `c8dc166e50edf9500ffe66cd766ac954a88dfde0` |
| `ReferencePhase.lean` | `be3bbd587b24b8f1ee9cad821c26f158245f9770` |
| `RotationAlignment.lean` | `d432fc7d9da46be88fa20b508c7198e9b27d0c1f` |
| `SourceProbes.lean` | `0c6c1d90e61b07398318720fefd168d78999f328` |

Only this additive review file is created by the reviewer. No Lean source, manuscript, gate, primary ref, integration ref, or main ref is changed by this review.
