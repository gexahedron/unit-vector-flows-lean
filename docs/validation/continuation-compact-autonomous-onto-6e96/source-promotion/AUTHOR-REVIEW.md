# Autonomous compact endpoint onto transfer: author review and remaining #213 scope

## Status and exact source

This is an authored research candidate, not an independent review or compiler acceptance. The source is `JainFirst/Pairwise/NativeCompactAutonomousEndpointOnto.lean`, 12,857 bytes, 222 LF, SHA256 `8e618eaaf7aa4f011d4c73c1f70a87e3851ccbacd57f9212a71b728988abb4be`. It has three public theorems, one explicit private smoothness helper and one local Fact instance. Generated elaborated declarations are not predicted.

The checkpoint is based on immutable main `3457495a14692575cef443df1410c23c4cba1e09`, tree `4395b6e232dd125b39e142168f3001a918e2def3`. Every direct import already exists there. The nineteen complete primary files recorded in SOURCE-PINS.json were retrieved and hashed in full; their declaration statements and proof portions relevant to the arguments below were read. Each recorded blob equals the corresponding entry of the complete, nontruncated 11,448-entry JainFirst tree `3b39c9761ff57a5e49cae73037eacdac27e6b23f`. This is a direct-input/OID check; a new full transitive source-closure computation has not been performed.

Only research paths are added. No existing theorem, selector, consumer, source, workflow, audit, manifest, blueprint status or original witness is changed.

## The stronger reusable production theorem

The useful existing result is `JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.spatialChartIndependenceH`, from `StageGluing/BaseCorrection/Onto/Bridge.lean`. Its statement is `SpatialChartIndependenceH` in the corresponding Interfaces file. It transfers onto-ness from the original `ActualStripStateRegular` witness to the derivative at zero of a supplied realized spatial-tube chart for the same autonomous datum, complete chords, full brane records, physical strip and weight, assuming that target derivative is Fredholm.

The underlying proof `surjective_of_actualStripStateRegular_of_realTube` includes the ambient Hamiltonian vector field in the residual derivative conjugacy. This is the arbitrary-Hamiltonian bridge. Its primary source is pinned separately from the older `CylindricalRegularity/Conjugacy/Bridge.lean`, whose `surjective_linearization_of_actualStripStateRegular` has an explicit zero-Hamiltonian premise. The older zero-H theorem cannot directly supply the nonzero-height compact physical attachment.

Production `Onto/Base.lean` demonstrates the canonical sphere-product ambient inclusion, its isometric tangent derivative, the ambient complex-structure extension and the actual height vector field. The present generalization uses those already proved ingredients for an arbitrary finite sphere product and exact autonomous end data, without assuming the package-level chart-independence statement: it calls the proved `spatialChartIndependenceH` directly.

## What the three theorems prove

| Theorem | Literal autonomous datum | Hamiltonian readback | Conclusion |
|---|---|---|---|
| `originalHeight_spatialLinearization_onto` | Supplied `P : StripData (sphereProductForm D)` | Explicit equality to the actual height for the supplied axes | The supplied realized target T's actual spatial linearization is onto |
| `selectedEnd_spatialLinearization_onto` | The same `Q.data p k` from the supplied EndFamily | Derived from `Q.sameHamiltonian p k` and literal originalHeightData | The same conclusion without choosing another p, k, family or datum |
| `originalFinal_spatialLinearization_onto` | The literal `originalFinalData hRef Jupper hUpper axes k` | Its existing zero-Hamiltonian theorem, with zero ambient height only for this exact final datum | The same conclusion with the supplied full final-frame branes retained |

The generic theorem retains the complete source witness explicitly: C, its possibly nonzero state x, C.SectionRealized, x in C.core, C.map x = u.map, C.sectionMap x = 0, and onto-ness of its derivative at x. It packages this exact tuple as ActualStripStateRegular. No source chart is recentered by assertion, and no x = 0 premise is introduced.

The target T is an independently supplied SpatialStripTube. It has its own background, open coefficient domain, actual G and F, smoothness and bounded-background membership. Its SectionRealized evidence is for the same P, input/output, lower and upper full BraneData records, and its zero-state map equals the same u.map. No equality of source/target coordinate spaces or planes is asserted. Existing chart independence supplies the genuine weighted transport between them.

The target linearization is the one computed by `spatialSection_hasFDerivAt_zero`. Its existing `spatialLinearization_ae` formula contains the derivative of the actual zeroth-order residual F, in addition to the longitudinal and principal terms. There is no replacement of this derivative by zero.

For selected data, `Q` denotes the actual CylindricalEndData.EndFamily, not the unrelated ordinary recovery packet. The EndFamily record already contains the exact Hamiltonian equality for every p and k. No EndMembers, new weight cap, new parameter choice or spectral premise is introduced merely to read that identity.

For final data, zero Hamiltonian is a theorem of that literal final-frame definition. The datum and the supplied moved lower/upper branes are retained. The proof does not identify a physical nonzero-height datum with its final-frame datum, and it does not claim that their full section operators are equal.

## Proof and API checks

1. The original source tuple constructs the exact ActualStripStateRegular predicate. Its definition and the source/target SectionRealized definitions are imported with direct `import all` statements where definitional access is used.

2. The canonical inclusion is `sphereProductInclusion D`. Its smoothness and tangent-model norm identity are the existing `sphereProductInclusion_contMDiff` and `norm_mvfderiv_sphereProductInclusion`.

3. The ambient complex structure is `roundSpatialAmbientStructure D P.complexStructure`. The existing inclusion-intertwining theorem is used unchanged. The sole private helper obtains C1 smoothness at each actual included sphere point from the existing ContDiffOn theorem on the genuine open ambient product domain.

4. The ambient Hamiltonian vector field is `spatialAmbientHeightField D axes`, composed with the second projection of the time/ambient product. The function equality for the actual time slice of P.hamiltonian is proved from hHamiltonian; then `spatialAmbientHeightField_eq` supplies the exact Hamiltonian vector-field identity. Smoothness follows from its existing continuous linear map structure. This retains the real height derivative.

5. The computed derivative equality for the supplied target transfers its explicit component Fredholm premise to the derivative required by spatialChartIndependenceH. The resulting onto derivative is rewritten back to the same spatialLinearization. The Fredholm premise is not discharged here and does not become an assertion of a completed splice inverse.

6. The selected specialization rewrites only Q.sameHamiltonian and the literal height definition. The final specialization uses originalFinalData_hamiltonian and explicitly expands the zero-height sum. The height definitions are directly imported with `import all` for that last computation.

All three public declarations use declaration-local original C/x and target T binders. Proof-only source regularity and target realization are explicit theorem arguments. There is no reliance on an ambient section variable silently entering a theorem.

## Required premises, and why this is a bounded component result

The target component Fredholm premise and its full SectionRealized construction are still inputs. They are independent prerequisites of this onto-transport lemma, not an established result of this candidate. In particular, the theorem does not derive an inverse from an assumed inverse; it transfers source onto-ness to a target whose closed-range/Fredholm property must be proved elsewhere.

This candidate alone cannot be used to claim directional Fredholmness, onto-ness at every slope, a right inverse with a uniform bound, rank one, a nonzero translation kernel vector, a phase response, finite/readout recovery on a half-strip, exact cutoff partitions, completed commutator bounds or the desired preglue sliced inverse. It supplies one missing typed attachment for the autonomous endpoint route.

The original packet, ordinary recovery data and physical phase are neither modified nor constructed by this source. Later callers must retain them and prove their actual compatibility when combining this endpoint component with the common assembler.

## Remaining family and consumer coverage

The root-reviewed ordinary route is fixed at `d7cdab6ee7779253627ae207dc7028d74d359f9e`: common OrdinaryAssembly, negative original ordinary caller and positive original ordinary caller. Its actual suppliers are typed to the original ordinary packet/StageWeight/sectionCoefficient interfaces. A finite maximum of constants does not turn those interfaces into compact or moving endpoint suppliers.

| Family or task | Existing reusable input | Remaining native attachment |
|---|---|---|
| Ordinary negative and positive endpoints | The two frozen signed callers and common OrdinaryAssembly | Pending ordinary prerequisite compilation/audit; preserve their exact physical phase vector and returned forward/reverse tuples |
| Physical compact autonomous end | Original height datum, original ActualStripStateRegular C/x, canonical ambient height/J, this generic onto transfer | Construct the same-state realized spatial target and prove its full coefficient/spectral component Fredholmness; then all-slope, translation/rank/phase and signed cut estimates |
| Selected compact autonomous end | The same Q.data p k and Q.sameHamiltonian, this selected specialization | The same target construction/Fredholm and all later native suppliers, using the original p, k, weight and full boundary records |
| Final-frame compact end | Exact originalFinalData and its full final branes, this final specialization | A realized target at the same represented solution, its component Fredholm proof, and the remaining signed operator/translation/cut/phase attachment |
| Ordinary/selected incoming and reverse mixed families | An ordinary side can use the already frozen signed route | The nonordinary side still needs its own typed target/operator/cut/phase supplier; neither side permits rechoosing the common datum |
| Moving family | The separately frozen ed44 moving caller retains literal tracks/full branes/same physical u and supplies the cylindrical endpoint theorem with its certificate | Uniform inverse norm, translation/kernel rank, phase response and completed cut/commutator attachment remain separate; this candidate changes no moving owner |
| Common continuation selector consumer | Current main contains the accepted stronger initial-selection modules | Existing ContinuationClassLocalConstancy/Consumer.exists_original_regular_parameter_with_class_constancy still calls the older exists_oneParameter_for_paperContinuations_mem_open; adoption must retain the same selected c and original full tuple |

The selector-consumer observation comes from the current immutable Consumer file recorded in SOURCE-PINS.json. Its old weak selector call is not edited. The nine continuation selection results do not automatically select or enrich the distinct autonomous ActualStripStateRegular endpoint charts.

## Validation status and next review

Pure JavaScript checks counted the three public heads, one private helper and one local instance, checked direct import existence and matched all nineteen primary-file blob OIDs against the complete current project tree. The source has no sorry, admit, axiom or unsafe command. All source bytes are retained in this checkpoint.

The workspace was unavailable during this authoring pass. No native parse, Lean elaboration, fresh compilation, kernel/audit acceptance, actual generated-origin count or complete dependency-closure validation is claimed. Independent mathematical/API review is required before production promotion. A later full-origin audit must enumerate actual generated declarations and verify the complete stored theorem types and private helper, with unchanged safety/closedness/axiom checks.

The full sliced-inverse action remains Open.
