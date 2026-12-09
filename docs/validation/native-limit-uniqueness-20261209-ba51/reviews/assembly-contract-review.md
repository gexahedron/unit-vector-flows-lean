# Independent contract review of Assembly and Main

Reviewer: `/root/paper_audit`. Scope: independently authored root assembly/family statements and their fit to the original action and manuscript. The reviewer authored the disc-energy/comparison dependencies and does not provide an independent acceptance review of those dependencies. This is a source review; complete compiler and exhaustive axiom evidence remain required.

## Verdict

`Assembly.UnaryLimitUniqueness` and the three closed public family theorems state the recorded same-configuration-sequence uniqueness action with the original endpoints, class stratum, and published building assignment. I found no Nonempty loophole, omitted stratum comparison, endpoint-only replacement, alternate perturbation family, or uniqueness hypothesis in the final family statements. No manuscript correction is indicated by this review.

## Exact action and scope

The node `ordinary-low-dimensional-compactification--limit-uniqueness` in `blueprint/milestones.json` quantifies every required pair S or P(s), every stage including the empty stage, original full chords, and one sequence of native unary configurations. It compares two designated compactified index-two endpoints of that same sequence and concludes equality of the endpoints. Its assumptions expressly distinguish this from injectivity on buildings which are not sequence limits and assert no existence of limits.

`UnaryLimitUniqueness` quantifies `input`, `output`, the full `RelativeClass` B, one original configuration sequence u, and c,c' in the original `Floer.V2.StableCompactification` of that class. Both convergence hypotheses use exactly u and the same original arity-one labels/input/output. Both assigned targets use `assembledFaceBuildings` with the original `discFaceBuilding`; the source is neither replaced nor passed to a quotient carrier. The conclusion is literal c=c', including the original class-indexed subtype.

The original carrier `Floer.V2.StableCompactification` is the sum of `D.OneDimensionalPolygons ... B` and the original stable-end subtype with class B. Its interior is therefore the original index-two translation-quotient stratum in unary arity, not an arbitrary abstract comparison set. The published `FaceBuildings.toFull` is the corresponding sum map; `interiorMap_of_pos` identifies its arity-one interior branch with the original one-level building. `discFaceBuilding_one` is definitionally the designated `faceBuildingAt` branch. The positive branch is the published `positiveFaceBuilding`.

## All six unordered comparisons

| Pair of strata | Implemented route |
| --- | --- |
| Interior / interior | `interior_fullConverges_unique`: accepted one-level readings, single-strip comparison, original unary quotient homeomorphism. |
| Interior / positive broken | `not_interior_and_positive_fullConverges`: same original sequence, one-level and ordered two-level native readings, energy exhaustion exclusion. |
| Interior / disc | `not_interior_and_disc_fullConverges`: positive mass of the original orbit representative in an interior window versus the same original-density disc exterior exhaustion. |
| Positive broken / positive broken | `positive_fullConverges_unique`: equality of the full intermediate Hamiltonian chord and both ordered original rigid quotient points, then equality of the original face. |
| Positive broken / disc | `not_positive_and_disc_fullConverges`: the exact outer nonstationary component supplied by the accepted broken reading at c-σ versus the same original-density disc exhaustion. |
| Disc / disc | `nativeFace_eq_of_fullConverges_of_monotone`: same source, same original full chord after the actual stationary-face equality, exact normalized disc area, positive affine comparison, original marked quotient/relative-class identification. |

`assembled_unary_fullConverges_unique` handles the four outer sum cases, while `face_fullConverges_unique` handles all four face-sum cases. The reversed mixed cases swap the two hypotheses; they do not impose an orientation or order on the putative endpoints. Both broken components retain their order. The only discarded data in the final subtype extensions are proofs, not classes, chord paths, indices, maps, or quotient points.

## Nonempty audit

The closed `UnaryLimitUniqueness` contract constructs `Nonempty (FullBuilding D J)` from the actual first configuration u(0), using its genuine moduli point and `interiorBuilding ... Nat.one_pos`. It does not assume an independently available building or assume an index-two interior exists. The sequence itself already supplies a configuration, and the accepted unary component stability constructs its actual one-level building.

This instance is required only because the existing total `interiorMap` has an unconstrained arity-zero fallback. The proof uses arity one throughout and rewrites `interiorMap_of_pos`; that fallback never enters a designated endpoint. `stage_limit_uniqueness`, `base_limit_uniqueness`, and `trine_limit_uniqueness` therefore contain no added Nonempty premise. The literal `*_fullConverges_unique` API corollaries retain the already-published API's instance, and are derived from those closed theorems. Proof irrelevance and the positive-arity branch prevent the arbitrary instance from affecting the conclusion.

## Exact retained families

`stage_limit_uniqueness` is quantified over the same supplied `OrdinaryStageFamily ... P` and arbitrary `s : Finset E`; it does not select another member, impose s≠∅, or replace `P.data s`. The accepted `Stage.pairData` is rfl for `P.data s`; `ordinary_compactMassReadback` is applied to precisely that datum and its original vertex/stage branes. The stage inputs, component stability, ambient inclusion, two-point charts, and πμ area theorem are concrete proved inputs. The base theorem is the specialization s=∅, without an extra hypothesis.

`trine_limit_uniqueness` is quantified over the same supplied family F and parameter aL; `Trine.pairData` is rfl for `F.data aL`. Its full-chord carrier is `HamiltonianChord (F.data aL) globalTrine globalEquators`. Its compact-mass theorem, fixed branes, embedding, component stability, chart input, and native area identity refer to precisely these data. Both direct public API statements keep B as the original full integral relative class, rather than only its Maslov index or energy.

## Retained disc-reader documentation

There is an exact dependency-interface clause to record: the `assumptions` field of `collar-coverage--disc-native-convergence` in `blueprint/milestones.json` says, "The retained reading is stageCarrierDiscReading / trineCarrierDiscReading, which equals stageDiscReading / trineDiscReading of the carrier face. Consumers use it and do not re-choose nodes or scales." `DiscNativeConvergence/Main.lean` also identifies these as the required-family retained readings.

The limit-uniqueness action itself has no supplied reading R, node sequence, scale sequence, representative choice, or output reading. Its inputs are the original configuration sequence and its two designated FullConverges endpoints. Using the published generic named `nativeDiscReading` internally therefore does not weaken this mathematical endpoint-uniqueness statement. The generic selection is performed once per supplied convergence hypothesis, and all subsequent core, area, overlap, and comparison results use every field of that same R together. No component of a reading is recombined with a different selection, and there is no new limit extraction.

Accordingly no additional actual-family equality lemma is mathematically necessary to close the recorded same-sequence endpoint theorem. Current provenance should accurately say that the proof uses the published generic named reading, not claim it literally invokes `stageCarrierDiscReading` or `trineCarrierDiscReading`. A downstream result whose conclusion constrains those named carrier nodes/scales must instead use `nativeFace_eq_of_retained_readings` or the original-reading comparison API with those exact objects, or prove the relevant equality transport; the current endpoint theorem does not impose that additional contract.

## Manuscript fit and remaining evidence

The relevant manuscript passage is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, the transverse monotone Floer discussion around lines 770–832: a rigid strip is nonstationary modulo longitudinal translation; the boundary of the one-dimensional strip moduli space consists of broken strips and Maslov-two discs on either side; fixed ends/index supply a common energy bound. This assembly establishes the uniqueness component for exactly that designated low-dimensional boundary list. It does not claim existence, the whole compactification, collars, arbitrary-building uniqueness, or the differential identity by itself. The known separate rerooting defect in the broad building interface is therefore not silently used as a uniqueness assumption here.

The recorded action compares one actual configuration sequence. The later `Gluing.nativeConv` predicate existentially permits lifts of a quotient sequence; direct use in its `FibreConvergence` uniqueness conjunct additionally requires the appropriate source-reparametrization/lift-invariance bridge. The present Main statements accurately expose the same-configuration theorem requested by the node; the subsequently added Consumer/FamilyConsumers bridge is reviewed separately in native-consumer-review.md, including the two different supplied lifts.

Remaining acceptance: fresh compilation of every owned source and actual-family consumer, exhaustive axiom audit, confirmation of source/evidence identity on the final commit, and independent review of the analytic proofs not authored by this reviewer. The graph must retain honest Open status until those gates are met.

## Reviewed source fingerprints

- `Assembly.lean`: `ed19eb2772eaa9f5d7a052cee441c12ceec8341ae09dbed1dc457e7540663d22`
- `Main.lean`: `9d5f59ff7abf48a0f983afde2bfd331412facc84fb6534d052aa352c2b741bb2`
- `StripNative.lean`: `22dcdf3a5aa453c15a87419402b10dc9e6d95d6d62ed5859688e6aba8440b5d1`
- `MixedNative.lean`: `c56360cf28dd1f7da380c247de520af2b26d0760697572926d10475a2eddaf27`
- `DiscNative.lean`: `748315135dd4f67d2f290d0b2943aa19fc8c0b0e76a3510cadedf240971c501a`

## Section-hypothesis and convention documentation refresh

Reviewed the targeted `include` commands in Assembly and Consumer: the physical mass, symplectic/embedding/chart, distinct-label and (only where used) monotone-area inputs are the same intended generic premises already described above. These commands retain proof-only section hypotheses in the actual declarations under Lean’s module semantics; they introduce no new mathematical assumption in the closed stage/base/trine contracts. The interior-versus-face exclusion correctly does not gain an unused area premise. The FamilyConsumers documentation now explicitly records paper x→y as native input=y/output=x for the same map and oriented class. Existing stage/trine transpose and boundary-class bridges justify this convention; no manuscript correction is needed.

## Family dependency reduction

Independently compared the latest Main and FamilyConsumers proof changes with the published DiscNativeConvergence.Families.stage_area and trine_area. The four inline case proofs are exactly those published proofs: the graph-vertex and graph-stage native Maslov-area identities for the two Option cases, and the original trine native boundary-area identity for each Bool case. The unnecessary broad Families import is replaced by the direct accepted geometry/area/chart imports. No theorem statement, retained P/F datum, full chord, relative-class stratum, designated building assignment or closed-contract premise changes. No new module or public theorem is introduced; the contribution remains 28 implementation origins and 114 required public heads. Source/native consumer compilation remains a separate gate.
