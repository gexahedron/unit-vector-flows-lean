# Autonomous endpoint attachment after the nine-family continuation selector

## Result and scope

The new nine-family predicate does **not** select autonomous endpoint charts. It selects original continuation charts and represented states for solutions of each actual `K.family.data c`, at one common initial parameter `c`. The original breaking-frame producer separately accepts an autonomous strip `u : Strip Pminus/Pplus`. Those are different typed inputs, even when their physical maps meet at the same complete chord.

At pinned main `95449711ad52a8c5c64f0ab22c7f789d4c35f41e`, there are useful, substantial autonomous interfaces already available. Compact end regularity retains an actual `StripSectionChart` and its represented state. Cylindrical member regularity retains an actual weighted physical section with its original frame, tube, symbol and reference-index certificate. Production also contains a directional right-inverse theorem for precisely that cylindrical weighted section. The remaining work is to attach those actual endpoint records to the required component operator, not to reinterpret the new continuation predicate as an endpoint predicate.

This is a bounded source/API attachment audit. It adds no mathematical premise, selector, source owner, workflow, compiler receipt or acceptance claim. The nine owners and their ten-root audit remain unchanged. The report does not claim a repository-wide absence result or a new manuscript error.

## Frozen inputs and validation boundary

The nine implementation owners and separate same-`c` Consumer proposal are frozen at `8173efa66ca14f45982370b4fc57bab05bdd706c`. Their audited ten-root research candidate is `2e1fb67621726df4e2c6fabd7260f1a548ce43aa`: 36 public theorem heads, 10 public definition heads and bodies, five private helper heads, plus every actual generated origin discovered by the accepted checker. No generated-origin count is predicted.

The core source reviews are root `011aedc422a648d909146013f8336faf17f50390` and independent `1aff8338fecf1c94c8478a9759c53849bd319476`. The audit specialization has independent source-design PASS at `01f5f833fd4be4b1635af3b2a2c17921999204e6`. These are source/design conclusions, not Lean acceptance.

The complete primary-file byte and Git-blob pins used here are in `SOURCE-PINS.json`. Primary production reads use main `95449711ad52a8c5c64f0ab22c7f789d4c35f41e`. Local searches used the older available immutable `5ceb6c9142e135eea4224b002142c639a39c1206` as a locator only; conclusions below are based on the individually fetched current primary files. The GitHub compare response from 5ceb to 954 was capped at 300 files and is not used as complete-change evidence.

## 1. Literal nine-case endpoint table

The table reads the exact `RetainedPaperFrames` branches in [Paper.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/95449711ad52a8c5c64f0ab22c7f789d4c35f41e/JainFirst/Unconditional/ContinuationBreakingFrames/Paper.lean). “Negative” means the autonomous datum of the negative breaking; “positive” means the datum of the positive breaking. The family parameter `c` affects the middle continuation datum, not the fixed endpoint datum in this table.

| Paper case | Negative autonomous datum | Positive autonomous datum | Required endpoint attachment |
|---|---|---|---|
| ordinary | `Pm.data s` | `Pp.data s` | Original ordinary-stage charts/operators. |
| compactPhysical | `originalHeightData … i` | Same physical datum | Physical compact autonomous chart; retain its nonzero Hamiltonian. |
| compactFinal | `originalFinalData … i` | Same final-frame datum | Genuine final-frame datum and moved lower brane, not a support-only relabelling. |
| ordinaryToIncoming | `Pord.data s` | Physical `(s,false)` | Ordinary attachment on one side, compact autonomous attachment on the other. |
| incomingToOrdinary | Physical `(s,false)` | `Pord.data s` | Same two attachments in reverse order. |
| selectedCompact | `Q.data pminus i` | `Q.data pplus i` | Each literal selected end datum; do not replace either parameter. |
| ordinaryToSelectedIncoming | `Pord.data s` | `Q.data p (s,false)` | Preserve the selected compact member. |
| selectedIncomingToOrdinary | `Q.data p (s,false)` | `Pord.data s` | Preserve the selected compact member. |
| selectedMoving | `retainedData hQ W p s bCyl` | Same retained datum | Autonomous cylindrical strips with the two actual endpoint profiles/tracks; preserve `forward` and all original parameters. |

For the moving case, the two lower endpoint sets are the original moving track at `chordStart` and `chordFinish`; they need not be interchangeable. The producer's `movingCollarCoordinates` uses the actual `retainedData_hamiltonian_zero` and the exact start/finish collar identities. The compact and moving frame factories supply the retained preglue/frame family. They do not by themselves assert surjectivity of each autonomous endpoint operator.

## 2. Why the existing inclusion does not close the chart attachment

[ContinuationCore.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/95449711ad52a8c5c64f0ab22c7f789d4c35f41e/JainFirst/Floer/ContinuationCore.lean) provides `Strip.toContinuation`. For the same `u : Strip P input output`, this is a continuation strip for the literal datum `ContinuationData.ofStripData P`, with constant boundary tracks, unchanged map, complete ends, equation and energy. This is a faithful geometric inclusion and should be reused.

It does not produce an `AdmissibleContinuationFamily`, a parameter `a` with `family.data a = ofStripData P`, a retained continuation chart, or a readout geometry certificate. In particular, the supplied paper `K.family.data c` has only exact negative/positive collars equal to P; it is not globally equal to `ofStripData P`.

The [AdmissibleContinuationFamily record](https://github.com/gexahedron/unit-vector-flows-lean/blob/95449711ad52a8c5c64f0ab22c7f789d4c35f41e/JainFirst/Unconditional/ContinuationData/PerturbationCore.lean) includes actual compactly supported Hamiltonian perturbations and a dense-directions property. A constant family is therefore not an automatic record constructor. Likewise, choosing a new regular continuation parameter would change the datum of the original autonomous strip.

The compact directional bundle has an explicit continuation-chart contract: its named-brane caller takes a `RetainedNativeChart family δ …`, its supplied represented state `x`, `ChartReadoutGeometry`, and the actual derivative's surjectivity. Its target is the sphere-product manifold. None of those types is converted automatically by `Strip.toContinuation`. The noncompact cylindrical target of the moving case is also a separate target from that sphere-product specialization.

## 3. What compact endpoint selection actually retains

Current [EndTupleRegular](https://github.com/gexahedron/unit-vector-flows-lean/blob/95449711ad52a8c5c64f0ab22c7f789d4c35f41e/JainFirst/Unconditional/CylindricalEndData/Selection/Interfaces.lean) quantifies over nonstationary strips of the literal `Q.data p (endIndex edge s k)` and returns `ActualStripStateRegular` at the original δ and actual named branes.

The [actual regularity record](https://github.com/gexahedron/unit-vector-flows-lean/blob/95449711ad52a8c5c64f0ab22c7f789d4c35f41e/JainFirst/Native/StripAnalysis/RelativeNativeStateRegularity.lean) retains:

1. an actual `StripSectionChart c`;
2. `c.SectionRealized` with both actual brane records;
3. a possibly nonzero state `b ∈ c.core`;
4. `c.map b = u.map` and `c.sectionMap b = 0`;
5. surjectivity of `fderiv ℝ c.sectionMap b`.

[SectionRealized](https://github.com/gexahedron/unit-vector-flows-lean/blob/95449711ad52a8c5c64f0ab22c7f789d4c35f41e/JainFirst/NativeInterface/V2/Strips.lean) includes the literal physical residual, full curved tangent traces, tubular realization, genuine completed trace, pointwise variation derivative and uniform frame value/inverse norm comparison. This is useful retained geometry. It is **not** the `ChartReadoutGeometry`/finite-background/coefficient record required by the compact continuation caller.

Production `Conjugacy.RealTube.nonempty_realTube` derives an actual real-coordinate tube from this same chart; it is not an unjustified new map. Production `surjective_linearization_of_actualStripStateRegular` can transfer surjectivity to a supplied physical spatial section, but its current contract explicitly assumes **zero Hamiltonian**. That assumption is valid for the retained cylindrical member and final zero-H models when their actual data establish it. It cannot be inserted for a physical compact Hamiltonian merely because a chord is an endpoint or stationary.

The compact physical attachment therefore still needs an actual autonomous physical-coefficient/frame bridge, preserving the selected chart/state or proving the necessary exact same-state transport. It must retain the true limiting zeroth coefficient when the Hamiltonian Hessian is nonzero. Alternatively, an INITIAL construction may retain a suitable autonomous physical chart and its readout certificate before choosing the endpoint regularity witness, with a same-witness projection to the existing weak predicate. Neither route is proved by the new nine-family continuation selector. No equality of independently chosen charts or states is claimed here.

The spectral window itself is not absent: `OriginalPacketCylindricalWeight` retains `CompactMemberSpectralWeight`, whose complete-chord data include both the actual physical flow spectrum and the genuine final-frame spectrum. The remaining bridge must use those original spectral facts; it should not introduce a new cap just because the continuation-chart interface has a different type.

## 4. Cylindrical endpoints already retain the physical section needed by a directional theorem

The current autonomous cylindrical route is stronger and more concrete.

* `RetainedSelectionWindows` retains the original outgoing/incoming selections at fixed r, η before choosing the cylindrical parameter.
* `RetainedMemberSelection` is the literal `MixedStageCobordismRelativeUniformFamilySelection` for `retainedData hQ W p s b` and the genuine graph embeddings.
* `CrossBlock.LevelRegular` returns a weighted `CobordismFixedBoundarySpatialSectionData C` on the SAME selected family tube/frame, its `MixedStageCobordismRelativeUniformWeightCertificate`, and surjectivity of `C.linearization`.
* That certificate retains the actual centre, zero, derivative, Fredholmness, same raw symbol as the original reference, exact reference index and physical slice for a nonstationary strip.
* The family retains the actual compact tube, ambient frame, positive-rate end readout jets, matrix profile, and weighted sections.

Most importantly, production [cylindrical_actualSection_directional_rightInverse](https://github.com/gexahedron/unit-vector-flows-lean/blob/95449711ad52a8c5c64f0ab22c7f789d4c35f41e/JainFirst/Pairwise/NativeCylindricalIndexTwoBoundaryDirectionalPhysicalExterior.lean) takes precisely this actual C, its original planes/frame, its onto proof, and one `|a| ≤ δ`. It derives Fredholmness and a right inverse for the **unweighted** completed operator with `stripDirectionalSymbol C.centreSymbol a`. It does not treat translation as a weighted isometry.

The local `hDirectional` construction in [SelectedSignedPair.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/95449711ad52a8c5c64f0ab22c7f789d4c35f41e/JainFirst/Pairwise/NativeCylindricalIndexTwoBoundarySelectedSignedPair.lean) already demonstrates the faithful assembly: use the SAME selected family frame/profile, actual zero-H chord faces, original lifts, transversality and the signed physical endpoint models; transport those models into that SAME frame; then call the physical exterior theorem for C. This avoids any RetainedNativeChart conversion.

This route still has precise endpoint-model inputs. `SelectedCylindricalSignedPhysicalEnds` includes both the full time-dependent end symbol and constant-core references invertible for all signed weights in the retained interval. These are genuine conclusions to derive, not acceptable new goal-shaped premises for the final paper caller.

## 5. Two endpoint-model routes, with different established scopes

There is an existing production INITIAL selector,
`select_originalPacket_and_regularCylindricalMembers_with_signedIncoming`,
in [SelectedGraphSignedWitness.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/95449711ad52a8c5c64f0ab22c7f789d4c35f41e/JainFirst/Pairwise/NativeCylindricalIndexTwoBoundarySelectedGraphSignedWitness.lean). It intersects the complete all-strip cap with a signed **incoming** physical cap before selecting δ, the original packet, end parameter, windows and member parameters. It returns the old regularity data and the incoming signed certificate for the same chosen tuple.

This is an honest first-choice route. It does not prove that an already fixed weaker `OriginalPacketCylindricalWeight` witness satisfies the extra cap. Its conclusion is incoming-only; the paper moving pair can use both actual profiles, so no outgoing conclusion may be inferred by relabelling the profile.

There is also already enough spectral information to investigate a direct route without a new weight choice. The existing `EdgeMemberSpectralRateWeight` clauses quantify over BOTH retained profiles and every actual member chord, retaining identity-flow `EndSpectralRealization`, admissibility of the original δ, and original endpoint rate witnesses with rate > δ. The frozen research theorem at `4d481341d46a9820b878b977370f1173f2bacc70`,
`exists_cobordismFixedBoundary_originalSpectralDirectionalEnd`,
constructs one actual framed endpoint symbol before all signed slopes from precisely an identity-flow spectrum, the same chord/lifts and actual frame/centre-coefficient identity.

That frozen theorem remains uncompiled and does not by itself contain the full global section attachment or the constant-core reference obligations of the production physical-exterior interface. It is a concrete starting point for a direct actual-C proof using the original spectral window. The genuine lower-brane record and tangent casts must be checked for each profile, not inferred from equality of supports. This audit therefore does **not** label a new signed cap as mathematically necessary, and does not label the direct route complete.

## 6. Required downstream adoption

The initial nine-family adoption should select one stronger continuation witness and project it to the weak Consumer at that same c. It must retain that continuation C/x for all later central-state estimates. Autonomous endpoint records remain separate inputs and must be unpacked once from their own original regularity/family selection.

A minimal next endpoint contribution can reuse the existing cylindrical physical-section theorem and extract the original selected-family fields explicitly. The remaining model attachment should be derived either from an already retained signed initial selector or directly from the hCyl spectral clauses at the fixed δ; no replacement δ, member, frame or phase is permitted. Compact physical endpoints require the distinct nonzero-H autonomous chart/coefficient bridge described above.

These are implementation attachment boundaries in the current proof development. They do not contradict the stated paper regularity of the components, and they do not establish the full gluing inverse, phase normalization or uniform all-breaking operator bound. The owned action remains Open.
