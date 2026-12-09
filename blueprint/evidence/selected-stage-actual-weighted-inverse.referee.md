# Independent source review: selected-stage actual weighted inverse

Review date: 2026-12-05. Reviewer: `selected_inverse_referee`.

**Verdict: PASS — source mathematics and the full retained-section contract.** The four additions prove continuous recovery of nearby actual same-ended native strips into zeros of the exact retained `selectedSection`, at the original weight and on the original tube. No mathematical gap or added solution-side hypothesis was found. This is a source review, separate from kernel verification and recursive axiom auditing.

## Exact source identity

The reviewed source SHA-256 bindings are:

| Source under `JainFirst/Pairwise/` | SHA-256 |
| --- | --- |
| `NativeSelectedStageInverseCoverage.lean` | `c63ae10b3c9f6fcb06772956c796de3eddb32586f690def4af08004f78de74fb` |
| `NativeSelectedStageInverseReadback.lean` | `07ad538ecc16d5d6319943753608e07a93ab3f167615b5bea305c457aad17329` |
| `NativeSelectedStageInverseTopology.lean` | `361e90b883e263c5f0986ea0d47df07132d7da5798120b08511cb487762ab10e` |
| `NativeSelectedStageActualWeightedInverse.lean` | `57e9540420e3d6a7de3b0e4acbbd53d8cf822d5a58f9556800e9dfa8b15e91fa` |

I read the root `AGENTS.md` and the current original node and all three prerequisites in `blueprint/atomic/catalogue.json` (read at SHA-256 `14f928c7d0fb865592cbaaeee4313da5c2d7da7ec7a65c58f28c71d68498221d`). I changed no Lean source, build artifact, Git state or blueprint record. Only this report and its verdict JSON are written by this review. Producer summaries and existing receipts were not used as mathematical proofs.

Relevant independently inspected supporting sources include:

| Source | SHA-256 |
| --- | --- |
| `JainFirst/Analysis/FredholmValueEstimate.lean` | `d4cd58741520c11b6fdd1ed247384947dff6ecfae4c9be423272dc3999c56100` |
| `JainFirst/Floer/V4/PairExistence/SpatialStripCoefficientOperator.lean` | `30ad0931257f680d8fa79379e199e5badc3ff58668fde03fc9486ffa6dff6db6` |
| `JainFirst/Unconditional/StageRegularity/Frame/SpatialRecovery.lean` | `23ddb048f6cf9b43fe36f666c7a64985e08b667afa3a45291eef8b0d2a9bf259` |
| `JainFirst/Unconditional/StageRegularity/Readout/ReverseTrace.lean` | `06f3150478b5421d06de59aaabf26984bfae8d687bb42fdb518233263c72681f` |
| `JainFirst/Native/StripAnalysis/CoordinateJetControl.lean` | `89b2cc93ecfa2f730161636a2aa8d3ac61bddc69c92143d3b228679f5a283885` |
| `JainFirst/Native/StripAnalysis/DifferenceDecay.lean` | `7fbbe3d7c0bc5baa3ef1bcd22394d53b137cacfb31c2081a73784d5260ce7f19` |
| `JainFirst/Floer/StripTopologyCore.lean` | `29699522fdd20dc2f81c18773378a64f105c20d1a413868cb999fe3e08fcd9c3` |

I also inspected `SelectedSection/{Interfaces,Main,ConsumerFit}.lean`, `SelectedEndJets/{Interfaces,Main,ConsumerFit}.lean`, `SelectedWeight/Interfaces.lean`, and the native strip definition.

## Exact original action and retained witnesses

The active action is `mixed-regularity--selected-actual-weighted-inverse`, “Recover nearby selected-stage strips continuously.” Its original assumptions require the same family `P`, the single original positive `δ` from selected-weight, the full original chord paths and branes, and exactly the retained `Cᵤ`, frame, tube and moving trace planes. The old zero-Hamiltonian supporting theorem alone was explicitly insufficient.

The public consumer `exists_nativeSelectedStage_actualWeightedInverse` (ActualWeightedInverse, lines 140–155) fixes arbitrary `P`, its original `hw : StageWeight G φ P δ`, a stage `s` with `hs : s ≠ ∅`, the complete original ordered chords `i o : mixedStageChord G (P.data s) s`, and an arbitrary actual strip `u : Strip (P.data s) i o`. Its conclusion uses the literal let-binding

```lean
let C := selectedSection G φ P hw hs u
```

and the state type is exactly `StripW1p δ C.planes 4`. It constructs an open set `O` of original compactified native maps, containing `u.map`, and a continuous function from the subtype of maps in `O` which are maps of actual strips of the same original datum and same `i,o`. Every value of that function belongs to `C.chart.region`, maps literally to the supplied native map, and is a zero of `C.chart.sectionMap`. Every input whose map is `u.map` is sent to `0`. The uniqueness clause quantifies over every zero in the full original `C.chart.region` representing that map.

There is no selection of another family, a smaller positive weight, an independently chosen section, a second frame/tube/plane witness, or different chord endpoints. The only analytic inputs to the generic theorem are the retained derivative's Fredholm property and original ambient end jets. The wrapper supplies these from `selectedSection_fredholm` for this exact `C` and `memberEndJets_of_stageWeight` for this exact `P,δ,s,i,o`. No derivative inverse, surjectivity, regular member, or nonstationarity is assumed. The actual Hamiltonian of `P.data s` is retained; the construction does not use a zero-Hamiltonian replacement datum or any unproved inverse of straightening.

## Stage scope and the separate base-stage action

The exact theorem covers every nonempty stage. This is exactly the domain of all three current prerequisite node contracts: selected-physical-section, selected-fredholm, and selected-end-jets each explicitly quantify `s ≠ ∅`, exclude `P(∅)`, and treat the full stage with disjoint final supports vacuously. `StageWeight` itself excludes the base stage, and the retained definition `selectedSection` requires `hs : s ≠ ∅`. Thus this theorem adds no narrowing to the retained-section action available from the chosen prerequisites.

The target's short prose statement does not repeat `s ≠ ∅`, but refers to “its retained completed section Cᵤ.” Its prerequisite records and the retained definition determine that domain. Acceptance metadata should state the nonempty-stage scope explicitly, to avoid reading the short statement as a new claim about every stage of `P`. Under that established scope the full action is proved. A reading that independently demanded `P(∅)` would remain unsupported: these additions do not construct a retained section, end gap or regularity for the base stage.

The separate active `mixed-regularity--base-stage` remains Open and has its own local-product contract. Nothing here proves that action or the all-stage continuation consequences that require it. This report does not count base-stage inverse coverage as established.

## Native coverage at the unchanged growing weight

`ambientDifference_memLp` (Coverage, lines 95–126) subtracts the common full parametrized end profiles before using the growing weight. For arbitrary actual `u,v : Strip A i o`, both original ambient maps have jets toward precisely `(if out then o else i).val (chordParameter t)`. `exists_stripDifference_jet_decay` cancels that same profile on both tails, preserving the original within-derivatives on the closed strip. Its first-jet consequence and `δ < rate` give `MemLp (stripJet δ (ι∘v − ι∘u)) 4` at exactly the original `δ`. Constants and tail lengths may depend on the strips; no uniform weighted norm bound or weighted closeness is presumed.

`exists_nativeNear_state` (Coverage, lines 132–228) separates this membership from closeness. Its smallness premise is only uniform unweighted ambient closeness on the actual compactified map square. It instantiates the finite recovery function `Q` for `MixedStageCompatibleCoreMap.ofStrip G u` and the literal `C.frame`. The supporting finite-dimensional recovery theorem proves one smooth inverse displacement function on a neighbourhood of the compact range of the centre's features. It derives its inverse from the actual canonical fibre derivative and radial projection and proves the recovered tube value equals the original sphere-product point. It is not a supplied strip recovery or an inverse of the infinite-dimensional Fredholm derivative.

The original canonical compact tube is identified by `C.compactTube_eq`. The inverse is chosen to land in half its radius only to place the newly constructed state strictly inside the same original tube region. No tube, region or section is replaced. The feature range is compact because the feature map is continuous on the compact square; the needed feature-derivative bound comes from the same retained `C.background` and `C.background_eq`. No unretained compactness or tail certificate for a freshly selected frame is required.

The reverse trace theorem is applied to this same `Q`, `C.frame`, and `C.tube`. It uses the actual vertex and stage branes, their uniformly locally connected compact embedded supports, the tube's boundary image and local boundary openness. The recovery path stays in the fibre ball and begins at zero, so inverse coordinates of points on each original brane lie in the exact retained moving trace plane. Both boundary sides are treated. The source does not infer a linear boundary condition merely from pointwise proximity.

`exists_stripCoordinateJet_bound` transfers original weighted first-jet membership through `Q`, uniformly over the actual compact features, using the literal growing weight on both sides. `exists_stripW1p_of_coordinateJet_bound` produces the genuine state of the original moving-plane completion. The half-radius value estimate gives membership in `C.tube.region`; coordinate smoothness and `hδ : 0 ≤ δ` give its smooth-core membership. The original tube map is then exactly `v.map`.

Finally, `section_zero_of_actual_map` (Coverage, lines 232–238) uses the `SectionRealized` identity of this exact `C.chart` on its core. The residual is the original `stripResidual A`; `v.equation` makes it zero almost everywhere. Thus the recovered state is an exact zero of the original retained section. `exists_nativeNear_actual_zero` combines these steps without adding weighted smallness.

## Full-region readback and native topology

`exists_compactReadback` (Readback, lines 51–96) applies the same canonical finite inverse to arbitrary continuous native maps in a genuinely open neighbourhood of `u.map`. Evaluation and postcomposition by the original sphere-product inclusion are continuous, and compactness of the square yields continuity into its continuous-map space. At the centre the inverse is identically zero.

`exists_continuousBoundedReadback` (Readback, lines 101–136) pulls that compactified coordinate field back to the full bounded coordinate field. For every `b` in the full unchanged `C.chart.region` whose map lies in the neighbourhood, tube injectivity identifies this reader with `C.tube.fullBoundedValue b`. This statement requires neither a zero equation nor a smaller weighted region. It is not restricted to the constructed smooth-core states. Both candidates are in the original fibre-radius ball, which is exactly the hypothesis used by tube injectivity.

The topology argument does not assert that a finite-dimensional inverse controls weighted derivatives on arbitrary maps. It proves that control on zeros using the actual Fredholm operator. `SpatialStripCoefficientOperator` gives the exact equality

```lean
C.chart.sectionMap b = B (C.tube.fullBoundedValue b) b
```

where `B` is continuous in the bounded-value norm on the original tube ball and `B 0 = C.linearization`. The full state still enters linearly through its original three weighted raw-jet readers. The full bounded-value reader is a continuous linear map and is injective on the original completed state space for `δ ≥ 0`.

I inspected `FredholmValueEstimate`. It obtains an estimate `‖x‖ ≤ K(‖Lx‖ + ‖Vx‖)` by a closed complement to the finite-dimensional kernel, the closed-range bound on its complement, and injectivity of `V` on the kernel. It then absorbs the small operator change for nonlinear zeros. The resulting difference estimate proves that convergence of the value readout at any zero implies convergence in the original state norm. It needs closed range and finite kernel, not an inverse or onto derivative. `exists_nativeZeroTopology` (Topology, lines 85–122) supplies precisely these consequences of `C.linearization.IsFredholm` and transfers the resulting embedding through the full-region bounded readback.

The small value ball used in this argument is pulled back to an open native-map neighbourhood. It imposes no extra state-side weighted-smallness premise: every full-region zero representing a map in that neighbourhood is included automatically by exact readback. The topology is the original one: `Maps = C(ChordInterval × ChordInterval, Pt)` with its compact-open/uniform topology. `StripTopologyCore` defines native strip topology by its actual compactified map. Thus the theorem's subtype of actual native maps uses the native topology, rather than a weighted topology inserted into its hypotheses.

## Continuous lift, centre and uniqueness

The generic final theorem (ActualWeightedInverse, lines 114–134) uses the proved private `native_map_neighbourhood_of_coverage` (lines 51–71) to transport pointwise native closeness into the open compact-map neighbourhood. It intersects that neighbourhood with the native zero-topology neighbourhood through the proved private topology lemma `actual_inverse_of_embedding_and_coverage` (lines 75–109). It first obtains a zero preimage for every actual map from the coverage proof. Any chosen preimage belongs to the zero subtype on which the physical map is an embedding. The embedding's inducing property then proves continuity of the chosen lift from the native-map subtype into the original weighted state space. The proof does not assume continuity of arbitrary choices or of the end-jet constants.

Embedding injectivity proves equality with every full-region zero representing the same map. Taking the original state `0`, using `C.tube.zero_mem_region` and `C.chart_centre`, proves the centre clause for every input whose map is `u.map`. The final readout therefore depends on the map rather than on a proof or a chosen native-strip witness. This establishes all clauses of the original retained-section action.

I independently re-read the final abstract-helper refactor and compared both public theorem headers with the preceding source snapshot. They are byte-identical: the generic header has SHA-256 `3a9fe535d1360d1f8be5095709d66fb3d2a4b02032ea34ec36679e45b0e1e61f`, and the selected-stage header has SHA-256 `37a5aefea7d11ac33f4f5fad13f8baa3d2e99bf9fd718e0ae8bb9984e18a363d`. The private topology helper proves the same choose/embedding/continuity/full-region uniqueness/centre argument over abstract spaces. The compact-map helper proves the same open-ball coverage statement before specialization. The local Pi-manifold instance is proved from the existing product manifold structure, and inclusion continuity is proved for the literal sphere-product inclusion. These changes add no geometric or analytic premise to either public contract.

## Kernel and audit status

This review ran no Lean/lake build, inspected no compiled theorem type, and produced no kernel or recursive axiom-audit receipt. A textual scan of the four additions found no `sorry`, `admit`, `sorryAx`, axiom declaration or unsafe proof bypass; that scan is not an elaborated-environment audit.

At finalization the coordinator notified exact-source strict PASS for all four listed source hashes: the three support sources were refreshed at their unchanged hashes and current direct input bindings, and the final assembly at `57e9540420e3d6a7de3b0e4acbbd53d8cf822d5a58f9556800e9dfa8b15e91fa` passed in 26.9 seconds. Those checks were not run by this review. The coordinated exhaustive axiom audit and its receipts are separate evidence; this report establishes neither their status nor a whole-project kernel claim. The source-mathematical PASS above must remain distinct from those verification decisions.
