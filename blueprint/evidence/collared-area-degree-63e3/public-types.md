# Exact elaborated public types for independent contract review

Byte/receipt consistency does not certify the mathematical contract or grant action acceptance.

Source profile: `reviewed_relative_binders_complete_audit_types`.

## JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_actualCollaredArea_eq_originalDegree

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.SelectedApplication`; kind: `theorem`; type fingerprint: `2948567597`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq E] {G : JainFirst.Graph V E}
  {φ : (v : V) → Fin 3 ≃ G.Incident v} {edge : E} {R : ℝ} {hR : 0 < R} [inst_3 : Fact (R < 1 / 8)]
  {axes : JainFirst.Dart E → JainFirst.Vec3} {U : Set (JainFirst.Dart E → ↑JainFirst.UnitSphere)}
  {Q :
    JainFirst.Unconditional.CylindricalEndData.EndFamily
      (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes U}
  (hQ :
    JainFirst.Unconditional.CylindricalEndData.EndMembers G φ edge
      (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : JainFirst.Pairwise.NativeCylindricalTestWindow hR) (s : Finset E) (p b : ↥JainFirst.Analysis.HilbertParameters)
  {forward : Bool}
  (K :
    JainFirst.Pairwise.NativeCylindricalSelectedComparison.Family G φ edge
      (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR
      (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) s axes
      (JainFirst.Unconditional.CylindricalAlignedMembers.retainedData hQ W p s b) forward)
  (input :
    JainFirst.Floer.HamiltonianChord (JainFirst.Unconditional.CylindricalAlignedMembers.retainedData hQ W p s b)
      (JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge
        (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
        (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
        (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
        (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward JainFirst.Floer.chordFinish)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
  (output :
    JainFirst.Floer.HamiltonianChord (JainFirst.Unconditional.CylindricalAlignedMembers.retainedData hQ W p s b)
      (JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge
        (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
        (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
        (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
        (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward JainFirst.Floer.chordStart)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
  (c c' : ↥JainFirst.Analysis.HilbertParameters)
  (u :
    JainFirst.Floer.ContinuationStrip (K.family.data c)
      (JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge
        (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
        (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
        (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
        (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward)
      (fun (x : JainFirst.Floer.ChordInterval) =>
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
      ↑input ↑output)
  (v :
    JainFirst.Floer.ContinuationStrip (K.family.data c')
      (JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge
        (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
        (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
        (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
        (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward)
      (fun (x : JainFirst.Floer.ChordInterval) =>
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
      ↑input ↑output),
  (JainFirst.Unconditional.CrossBlock.pairArea (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding G φ edge
          (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
            (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes (∅, false))
          (JainFirst.Pairwise.contDiff_cylindricalTestProfile
            (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).H
            ((JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).C + 1)))
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding edge hR s)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range G φ edge
          (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
            (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes (∅, false))
          (JainFirst.Pairwise.contDiff_cylindricalTestProfile
            (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).H
            ((JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).C + 1)))
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range edge hR s)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian G φ edge
          (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
            (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes (∅, false))
          (JainFirst.Pairwise.contDiff_cylindricalTestProfile
            (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).H
            ((JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).C + 1)))
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian edge hR s))
      ((JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredClass
          (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W)
          (JainFirst.Pairwise.NativeCylindricalSelectedComparison.continuous_movingBoundaryClock forward) u
          (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
            (JainFirst.Pairwise.NativeCylindricalGraph.originalMovedLower G
              (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes))
          (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
            (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
          (fun (x : JainFirst.Floer.ChordInterval) => rfl) fun (x : JainFirst.Floer.ChordInterval) =>
          JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_support edge hR s) -
        JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredClass
          (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W)
          (JainFirst.Pairwise.NativeCylindricalSelectedComparison.continuous_movingBoundaryClock forward) v
          (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
            (JainFirst.Pairwise.NativeCylindricalGraph.originalMovedLower G
              (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes))
          (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
            (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
          (fun (x : JainFirst.Floer.ChordInterval) => rfl) fun (x : JainFirst.Floer.ChordInterval) =>
          JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_support edge hR s) =
    2 * Real.pi *
      ↑(∑ e : E,
          (JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation G φ edge
              (JainFirst.Floer.V4.chordTimeOneHomeomorph
                (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
                  (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                  (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                  (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes
                  (∅, false))
                (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
              (JainFirst.Floer.V4.chordTimeOneHomotopic
                (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
                  (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                  (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                  (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes
                  (∅, false))
                (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
              hR Fact.out s (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).outgoingProfile)
            ((JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredClass
                (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W)
                (JainFirst.Pairwise.NativeCylindricalSelectedComparison.continuous_movingBoundaryClock forward) u
                (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                  (JainFirst.Pairwise.NativeCylindricalGraph.originalMovedLower G
                    (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                    (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                    (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes))
                (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                  (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
                (fun (x : JainFirst.Floer.ChordInterval) => rfl) fun (x : JainFirst.Floer.ChordInterval) =>
                JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_support edge hR s) -
              JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredClass
                (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W)
                (JainFirst.Pairwise.NativeCylindricalSelectedComparison.continuous_movingBoundaryClock forward) v
                (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                  (JainFirst.Pairwise.NativeCylindricalGraph.originalMovedLower G
                    (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                    (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                    (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes))
                (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                  (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
                (fun (x : JainFirst.Floer.ChordInterval) => rfl) fun (x : JainFirst.Floer.ChordInterval) =>
                JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_support edge hR s)
            e)
```

## JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_cappedArea_eq_originalDegree_of_originalPacketWeight

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.SelectedApplication`; kind: `theorem`; type fingerprint: `695175780`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq E] {G : JainFirst.Graph V E}
  {φ : (v : V) → Fin 3 ≃ G.Incident v} {edge : E} {R : ℝ} {hR : 0 < R} [inst_3 : Fact (R < 1 / 8)]
  {axes : JainFirst.Dart E → JainFirst.Vec3} {U : Set (JainFirst.Dart E → ↑JainFirst.UnitSphere)}
  {Q :
    JainFirst.Unconditional.CylindricalEndData.EndFamily
      (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes U}
  (hQ :
    JainFirst.Unconditional.CylindricalEndData.EndMembers G φ edge
      (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : JainFirst.Pairwise.NativeCylindricalTestWindow hR) (s : Finset E) (p b : ↥JainFirst.Analysis.HilbertParameters)
  (ordinaryAxes : JainFirst.Dart E → JainFirst.Vec3) {ε : ℝ}
  (F : JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : ↥JainFirst.Analysis.HilbertParameters)
  {δ : ℝ},
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker.OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ →
    edge ∉ s →
      ∀ {forward : Bool}
        (K :
          JainFirst.Pairwise.NativeCylindricalSelectedComparison.Family G φ edge
            (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR
            (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) s axes
            (JainFirst.Unconditional.CylindricalAlignedMembers.retainedData hQ W p s b) forward)
        (input :
          JainFirst.Floer.HamiltonianChord (JainFirst.Unconditional.CylindricalAlignedMembers.retainedData hQ W p s b)
            (JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge
              (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
              (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward
              JainFirst.Floer.chordFinish)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
        (output :
          JainFirst.Floer.HamiltonianChord (JainFirst.Unconditional.CylindricalAlignedMembers.retainedData hQ W p s b)
            (JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge
              (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
              (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward JainFirst.Floer.chordStart)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support),
        ∃ (n : ℕ) (ψminus :
          PartialDiffeomorph
            (((modelWithCornersSelf ℝ ℂ).prod
                  ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod
                    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod
              (JainFirst.Floer.sphereProductModel (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)))
            (modelWithCornersSelf ℝ (JainFirst.BoundaryCoordinates n))
            (JainFirst.Pairwise.CobordismFixedBoundaryAmbient
              (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge → ↑JainFirst.UnitSphere))
            (JainFirst.BoundaryCoordinates n) ↑⊤)
          (ψplus :
          PartialDiffeomorph
            (((modelWithCornersSelf ℝ ℂ).prod
                  ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod
                    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod
              (JainFirst.Floer.sphereProductModel (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)))
            (modelWithCornersSelf ℝ (JainFirst.BoundaryCoordinates n))
            (JainFirst.Pairwise.CobordismFixedBoundaryAmbient
              (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge → ↑JainFirst.UnitSphere))
            (JainFirst.BoundaryCoordinates n) ↑⊤)
          (_Gminus :
          JainFirst.Unconditional.ContinuationCollaredClass.CenteredBoundaryGeometry ψminus
            (↑output JainFirst.Floer.chordStart)
            (JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge
              (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
              (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward JainFirst.Floer.chordStart)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
          (_Gplus :
          JainFirst.Unconditional.ContinuationCollaredClass.CenteredBoundaryGeometry ψplus
            (↑input JainFirst.Floer.chordStart)
            (JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge
              (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
              (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward
              JainFirst.Floer.chordFinish)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support),
          ∀ (c c' : ↥JainFirst.Analysis.HilbertParameters)
            (u :
              JainFirst.Floer.ContinuationStrip (K.family.data c)
                (JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge
                  (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                  (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                  (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
                  (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward)
                (fun (x : JainFirst.Floer.ChordInterval) =>
                  (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
                ↑input ↑output)
            (v :
              JainFirst.Floer.ContinuationStrip (K.family.data c')
                (JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge
                  (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                  (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                  (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
                  (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward)
                (fun (x : JainFirst.Floer.ChordInterval) =>
                  (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
                ↑input ↑output),
            ∃ (capsU :
              JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps
                (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) forward u
                (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                  (JainFirst.Pairwise.NativeCylindricalGraph.originalMovedLower G
                    (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                    (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                    (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes))
                (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                  (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
                ψminus ψplus)
              (capsV :
              JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps
                (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) forward v
                (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                  (JainFirst.Pairwise.NativeCylindricalGraph.originalMovedLower G
                    (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                    (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                    (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes))
                (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                  (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
                ψminus ψplus)
              (hSewnU :
              JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.SewnReadbacks
                (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) capsU)
              (hSewnV :
              JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.SewnReadbacks
                (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) capsV)
              (N : ℕ),
              ∀ j ≥ N,
                ∀ k ≥ N,
                  (JainFirst.Unconditional.CrossBlock.pairArea
                        (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)
                        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding G φ edge
                          (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
                            (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
                            axes (∅, false))
                          (JainFirst.Pairwise.contDiff_cylindricalTestProfile
                            (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).H
                            ((JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).C + 1)))
                        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding edge hR s)
                        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range G φ edge
                          (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
                            (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
                            axes (∅, false))
                          (JainFirst.Pairwise.contDiff_cylindricalTestProfile
                            (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).H
                            ((JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).C + 1)))
                        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range edge hR s)
                        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian G φ edge
                          (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
                            (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
                            axes (∅, false))
                          (JainFirst.Pairwise.contDiff_cylindricalTestProfile
                            (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).H
                            ((JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).C + 1)))
                        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian edge hR s))
                      ((JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.cappedWindow
                            (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) capsU
                            (fun (x : JainFirst.Floer.ChordInterval) => rfl)
                            (fun (x : JainFirst.Floer.ChordInterval) =>
                              JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_support edge hR s)
                            hSewnU j).polygonClass -
                        (JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.cappedWindow
                            (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) capsV
                            (fun (x : JainFirst.Floer.ChordInterval) => rfl)
                            (fun (x : JainFirst.Floer.ChordInterval) =>
                              JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_support edge hR s)
                            hSewnV k).polygonClass) =
                    2 * Real.pi *
                      ↑(∑ e : E,
                          (JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation G φ edge
                              (JainFirst.Floer.V4.chordTimeOneHomeomorph
                                (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
                                  (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                                  (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                                  (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR
                                    edge)
                                  axes (∅, false))
                                (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
                              (JainFirst.Floer.V4.chordTimeOneHomotopic
                                (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
                                  (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                                  (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                                  (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR
                                    edge)
                                  axes (∅, false))
                                (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
                              hR Fact.out s
                              (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).outgoingProfile)
                            ((JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.cappedWindow
                                  (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) capsU
                                  (fun (x : JainFirst.Floer.ChordInterval) => rfl)
                                  (fun (x : JainFirst.Floer.ChordInterval) =>
                                    JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_support edge hR s)
                                  hSewnU j).polygonClass -
                              (JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.cappedWindow
                                  (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) capsV
                                  (fun (x : JainFirst.Floer.ChordInterval) => rfl)
                                  (fun (x : JainFirst.Floer.ChordInterval) =>
                                    JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_support edge hR s)
                                  hSewnV k).polygonClass)
                            e)
```

## JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRelativeContinuation_actualCollaredArea_eq_originalDegree

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.SelectedRelativeApplication`; kind: `theorem`; type fingerprint: `3024123799`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq E] {G : JainFirst.Graph V E}
  {φ : (v : V) → Fin 3 ≃ G.Incident v} {edge : E} {R : ℝ} {hR : 0 < R} [inst_3 : Fact (R < 1 / 8)]
  {axes : JainFirst.Dart E → JainFirst.Vec3} {U : Set (JainFirst.Dart E → ↑JainFirst.UnitSphere)}
  {Q :
    JainFirst.Unconditional.CylindricalEndData.EndFamily
      (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes U}
  (hQ :
    JainFirst.Unconditional.CylindricalEndData.EndMembers G φ edge
      (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : JainFirst.Pairwise.NativeCylindricalTestWindow hR) (s : Finset E) (p b : ↥JainFirst.Analysis.HilbertParameters)
  {forward : Bool}
  (Kfirst :
    JainFirst.Pairwise.NativeCylindricalSelectedComparison.Family G φ edge
      (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR
      (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) s axes
      (JainFirst.Unconditional.CylindricalAlignedMembers.retainedData hQ W p s b) forward)
  (Ksecond :
    JainFirst.Pairwise.NativeCylindricalSelectedComparison.Family G φ edge
      (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR
      (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) s axes
      (JainFirst.Unconditional.CylindricalAlignedMembers.retainedData hQ W p s b) !forward)
  (bfirst bsecond : ↥JainFirst.Analysis.HilbertParameters)
  (input output :
    JainFirst.Floer.HamiltonianChord (JainFirst.Unconditional.CylindricalAlignedMembers.retainedData hQ W p s b)
      (JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge
        (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
        (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
        (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
        (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward JainFirst.Floer.chordStart)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
  {T T' : ℝ} (hT : 0 ≤ T) (hT' : 0 ≤ T')
  (c c' : ↥JainFirst.Analysis.HilbertParameters × ↥JainFirst.Analysis.HilbertParameters)
  (u :
    JainFirst.Floer.ContinuationStrip
      (JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData Kfirst.family Ksecond.family bfirst bsecond T
        c)
      (JainFirst.Pairwise.NativeRelativeContinuationMoving.lowerTrack G edge
        (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
        (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
        (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
        (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward T)
      (fun (x : JainFirst.Floer.ChordInterval) =>
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
      ↑input ↑output)
  (v :
    JainFirst.Floer.ContinuationStrip
      (JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData Kfirst.family Ksecond.family bfirst bsecond T'
        c')
      (JainFirst.Pairwise.NativeRelativeContinuationMoving.lowerTrack G edge
        (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
        (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
        (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
        (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward T')
      (fun (x : JainFirst.Floer.ChordInterval) =>
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
      ↑input ↑output),
  (JainFirst.Unconditional.CrossBlock.pairArea (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding G φ edge
          (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
            (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes (∅, false))
          (JainFirst.Pairwise.contDiff_cylindricalTestProfile
            (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).H
            ((JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).C + 1)))
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding edge hR s)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range G φ edge
          (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
            (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes (∅, false))
          (JainFirst.Pairwise.contDiff_cylindricalTestProfile
            (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).H
            ((JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).C + 1)))
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range edge hR s)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian G φ edge
          (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
            (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes (∅, false))
          (JainFirst.Pairwise.contDiff_cylindricalTestProfile
            (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).H
            ((JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).C + 1)))
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian edge hR s))
      ((JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredClass
          (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W)
          (JainFirst.Pairwise.NativeContinuationBoundaryCollar.continuous_relativeCompactClock forward hT) u
          (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
            (JainFirst.Pairwise.NativeCylindricalGraph.originalMovedLower G
              (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes))
          (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
            (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
          (fun (x : JainFirst.Floer.ChordInterval) => rfl) fun (x : JainFirst.Floer.ChordInterval) =>
          JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_support edge hR s) -
        JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredClass
          (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W)
          (JainFirst.Pairwise.NativeContinuationBoundaryCollar.continuous_relativeCompactClock forward hT') v
          (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
            (JainFirst.Pairwise.NativeCylindricalGraph.originalMovedLower G
              (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes))
          (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
            (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
          (fun (x : JainFirst.Floer.ChordInterval) => rfl) fun (x : JainFirst.Floer.ChordInterval) =>
          JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_support edge hR s) =
    2 * Real.pi *
      ↑(∑ e : E,
          (JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation G φ edge
              (JainFirst.Floer.V4.chordTimeOneHomeomorph
                (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
                  (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                  (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                  (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes
                  (∅, false))
                (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
              (JainFirst.Floer.V4.chordTimeOneHomotopic
                (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
                  (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                  (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                  (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes
                  (∅, false))
                (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
              hR Fact.out s (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).outgoingProfile)
            ((JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredClass
                (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W)
                (JainFirst.Pairwise.NativeContinuationBoundaryCollar.continuous_relativeCompactClock forward hT) u
                (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                  (JainFirst.Pairwise.NativeCylindricalGraph.originalMovedLower G
                    (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                    (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                    (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes))
                (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                  (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
                (fun (x : JainFirst.Floer.ChordInterval) => rfl) fun (x : JainFirst.Floer.ChordInterval) =>
                JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_support edge hR s) -
              JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredClass
                (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W)
                (JainFirst.Pairwise.NativeContinuationBoundaryCollar.continuous_relativeCompactClock forward hT') v
                (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                  (JainFirst.Pairwise.NativeCylindricalGraph.originalMovedLower G
                    (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                    (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                    (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes))
                (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                  (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
                (fun (x : JainFirst.Floer.ChordInterval) => rfl) fun (x : JainFirst.Floer.ChordInterval) =>
                JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_support edge hR s)
            e)
```

## JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRelativeContinuation_area_eq_originalDegree_of_originalPacketWeight

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.SelectedRelativeApplication`; kind: `theorem`; type fingerprint: `527207083`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq E] {G : JainFirst.Graph V E}
  {φ : (v : V) → Fin 3 ≃ G.Incident v} {edge : E} {R : ℝ} {hR : 0 < R} [inst_3 : Fact (R < 1 / 8)]
  {axes : JainFirst.Dart E → JainFirst.Vec3} {U : Set (JainFirst.Dart E → ↑JainFirst.UnitSphere)}
  {Q :
    JainFirst.Unconditional.CylindricalEndData.EndFamily
      (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) axes U}
  (hQ :
    JainFirst.Unconditional.CylindricalEndData.EndMembers G φ edge
      (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : JainFirst.Pairwise.NativeCylindricalTestWindow hR) (s : Finset E) (p b : ↥JainFirst.Analysis.HilbertParameters)
  (ordinaryAxes : JainFirst.Dart E → JainFirst.Vec3) {ε : ℝ}
  (F : JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : ↥JainFirst.Analysis.HilbertParameters)
  {δ : ℝ},
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker.OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ →
    edge ∉ s →
      ∀ {forward : Bool}
        (Kfirst :
          JainFirst.Pairwise.NativeCylindricalSelectedComparison.Family G φ edge
            (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR
            (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) s axes
            (JainFirst.Unconditional.CylindricalAlignedMembers.retainedData hQ W p s b) forward)
        (Ksecond :
          JainFirst.Pairwise.NativeCylindricalSelectedComparison.Family G φ edge
            (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR
            (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) s axes
            (JainFirst.Unconditional.CylindricalAlignedMembers.retainedData hQ W p s b) !forward)
        (bfirst bsecond : ↥JainFirst.Analysis.HilbertParameters)
        (input output :
          JainFirst.Floer.HamiltonianChord (JainFirst.Unconditional.CylindricalAlignedMembers.retainedData hQ W p s b)
            (JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge
              (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
              (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward JainFirst.Floer.chordStart)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support),
        ∃ (n : ℕ) (ψminus :
          PartialDiffeomorph
            (((modelWithCornersSelf ℝ ℂ).prod
                  ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod
                    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod
              (JainFirst.Floer.sphereProductModel (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)))
            (modelWithCornersSelf ℝ (JainFirst.BoundaryCoordinates n))
            (JainFirst.Pairwise.CobordismFixedBoundaryAmbient
              (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge → ↑JainFirst.UnitSphere))
            (JainFirst.BoundaryCoordinates n) ↑⊤)
          (ψplus :
          PartialDiffeomorph
            (((modelWithCornersSelf ℝ ℂ).prod
                  ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod
                    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod
              (JainFirst.Floer.sphereProductModel (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)))
            (modelWithCornersSelf ℝ (JainFirst.BoundaryCoordinates n))
            (JainFirst.Pairwise.CobordismFixedBoundaryAmbient
              (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge → ↑JainFirst.UnitSphere))
            (JainFirst.BoundaryCoordinates n) ↑⊤)
          (_Gminus :
          JainFirst.Unconditional.ContinuationCollaredClass.CenteredBoundaryGeometry ψminus
            (↑output JainFirst.Floer.chordStart)
            (JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge
              (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
              (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward JainFirst.Floer.chordStart)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
          (_Gplus :
          JainFirst.Unconditional.ContinuationCollaredClass.CenteredBoundaryGeometry ψplus
            (↑input JainFirst.Floer.chordStart)
            (JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge
              (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
              (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
              (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward JainFirst.Floer.chordStart)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support),
          ∀ (T : ℝ),
            0 ≤ T →
              ∀ (c : ↥JainFirst.Analysis.HilbertParameters × ↥JainFirst.Analysis.HilbertParameters)
                (u :
                  JainFirst.Floer.ContinuationStrip
                    (JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData Kfirst.family Ksecond.family
                      bfirst bsecond T c)
                    (JainFirst.Pairwise.NativeRelativeContinuationMoving.lowerTrack G edge
                      (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
                      (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward T)
                    (fun (x : JainFirst.Floer.ChordInterval) =>
                      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
                    ↑input ↑output)
                (T' : ℝ),
                0 ≤ T' →
                  ∀ (c' : ↥JainFirst.Analysis.HilbertParameters × ↥JainFirst.Analysis.HilbertParameters)
                    (v :
                      JainFirst.Floer.ContinuationStrip
                        (JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData Kfirst.family Ksecond.family
                          bfirst bsecond T' c')
                        (JainFirst.Pairwise.NativeRelativeContinuationMoving.lowerTrack G edge
                          (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                          (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                          (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
                          (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) axes forward T')
                        (fun (x : JainFirst.Floer.ChordInterval) =>
                          (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s).support)
                        ↑input ↑output),
                    ∃ (capsU :
                      JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps
                        (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) forward u
                        (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                          (JainFirst.Pairwise.NativeCylindricalGraph.originalMovedLower G
                            (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
                            axes))
                        (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                          (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
                        ψminus ψplus
                        (fun (r : ℝ) =>
                          JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock forward T
                            (JainFirst.Floer.stripParameter r))
                        (-T) (T + 1))
                      (capsV :
                      JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps
                        (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) forward v
                        (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                          (JainFirst.Pairwise.NativeCylindricalGraph.originalMovedLower G
                            (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
                            axes))
                        (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                          (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
                        ψminus ψplus
                        (fun (r : ℝ) =>
                          JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock forward T'
                            (JainFirst.Floer.stripParameter r))
                        (-T') (T' + 1))
                      (hSewnU :
                      JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.SewnReadbacks
                        (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) capsU)
                      (hSewnV :
                      JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.SewnReadbacks
                        (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) capsV),
                      have hPhysicalClock :
                        ContDiff ℝ ↑⊤ fun (r : ℝ) =>
                          JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock forward T
                            (JainFirst.Floer.stripParameter r) :=
                        ContDiff.comp
                          (JainFirst.Pairwise.NativeRelativeContinuationMoving.contDiff_compactClock_stripParameter
                            forward)
                          (ContDiff.prodMk contDiff_const contDiff_id);
                      have hPhysicalClock' :
                        ContDiff ℝ ↑⊤ fun (r : ℝ) =>
                          JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock forward T'
                            (JainFirst.Floer.stripParameter r) :=
                        ContDiff.comp
                          (JainFirst.Pairwise.NativeRelativeContinuationMoving.contDiff_compactClock_stripParameter
                            forward)
                          (ContDiff.prodMk contDiff_const contDiff_id);
                      ∃ (N : ℕ),
                        ∀ j ≥ N,
                          ∀ k ≥ N,
                            (JainFirst.Unconditional.CrossBlock.pairArea
                                  (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)
                                  (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding G φ edge
                                    (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
                                      (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                                      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                                      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR
                                        edge)
                                      axes (∅, false))
                                    (JainFirst.Pairwise.contDiff_cylindricalTestProfile
                                      (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).H
                                      ((JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).C + 1)))
                                  (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding edge hR s)
                                  (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range G φ edge
                                    (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
                                      (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                                      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                                      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR
                                        edge)
                                      axes (∅, false))
                                    (JainFirst.Pairwise.contDiff_cylindricalTestProfile
                                      (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).H
                                      ((JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).C + 1)))
                                  (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range edge hR s)
                                  (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian G φ
                                    edge
                                    (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
                                      (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E))
                                      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge)
                                      (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR
                                        edge)
                                      axes (∅, false))
                                    (JainFirst.Pairwise.contDiff_cylindricalTestProfile
                                      (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).H
                                      ((JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W).C + 1)))
                                  (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian edge
                                    hR s))
                                ((JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.cappedWindow
                                      (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) capsU
                                      hPhysicalClock (fun (x : JainFirst.Floer.ChordInterval) => rfl)
                                      (fun (x : JainFirst.Floer.ChordInterval) =>
                                        JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_support edge hR s)
                                      hSewnU j).polygonClass -
                                  (JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.cappedWindow
                                      (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) capsV
                                      hPhysicalClock' (fun (x : JainFirst.Floer.ChordInterval) => rfl)
                                      (fun (x : JainFirst.Floer.ChordInterval) =>
                                        JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_support edge hR s)
                                      hSewnV k).polygonClass) =
                              2 * Real.pi *
                                ↑(∑ e : E,
                                    (JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation G φ edge
                                        (JainFirst.Floer.V4.chordTimeOneHomeomorph
                                          (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
                                            (JainFirst.Native.Slice.Block.productStructure_compatible
                                              (JainFirst.Dart E))
                                            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR
                                              edge)
                                            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible
                                              hR edge)
                                            axes (∅, false))
                                          (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
                                        (JainFirst.Floer.V4.chordTimeOneHomotopic
                                          (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData
                                            (JainFirst.Native.Slice.Block.productStructure_compatible
                                              (JainFirst.Dart E))
                                            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR
                                              edge)
                                            (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible
                                              hR edge)
                                            axes (∅, false))
                                          (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
                                        hR Fact.out s
                                        (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow
                                            W).outgoingProfile)
                                      ((JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.cappedWindow
                                            (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) capsU
                                            hPhysicalClock (fun (x : JainFirst.Floer.ChordInterval) => rfl)
                                            (fun (x : JainFirst.Floer.ChordInterval) =>
                                              JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_support edge
                                                hR s)
                                            hSewnU j).polygonClass -
                                        (JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.cappedWindow
                                            (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) capsV
                                            hPhysicalClock' (fun (x : JainFirst.Floer.ChordInterval) => rfl)
                                            (fun (x : JainFirst.Floer.ChordInterval) =>
                                              JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_support edge
                                                hR s)
                                            hSewnV k).polygonClass)
                                      e)
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.actualCollaredClass_area_eq_originalDegree_of_endClocks

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.ActualClasses`; kind: `theorem`; type fingerprint: `695133986`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq E] (G : JainFirst.Graph V E)
  (φ : (v : V) → Fin 3 ≃ G.Incident v) (edge : E)
  (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (JainFirst.Dart E))) {R : ℝ} (hR : 0 < R)
  [inst_3 : Fact (R < 1 / 8)] (s : Finset E) (W : JainFirst.Pairwise.NativeCylindricalTestWindow hR)
  {K K' :
    JainFirst.Floer.ContinuationData
      (JainFirst.Pairwise.NativeCylindricalEdgeFirst.edgeForm
        (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge))}
  {lower upper lower' upper' :
    JainFirst.Floer.ChordInterval →
      Set
        (JainFirst.Pairwise.CobordismFixedBoundaryAmbient
          (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge → ↑JainFirst.UnitSphere))}
  {input output :
    C(JainFirst.Floer.ChordInterval,
      JainFirst.Pairwise.CobordismFixedBoundaryAmbient
        (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge → ↑JainFirst.UnitSphere))}
  {clock clock' : JainFirst.Floer.ChordInterval → ℝ} (hclock : Continuous clock) (hclock' : Continuous clock')
  (u : JainFirst.Floer.ContinuationStrip K lower upper input output)
  (v : JainFirst.Floer.ContinuationStrip K' lower' upper' input output)
  (hLower :
    ∀ (c : JainFirst.Floer.ChordInterval),
      lower c =
        JainFirst.Pairwise.cobordismFixedBoundaryLower
          (JainFirst.Floer.PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c))
          (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
            (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
  (hUpper :
    ∀ (c : JainFirst.Floer.ChordInterval),
      upper c =
        JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
          (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
  (hLower' :
    ∀ (c : JainFirst.Floer.ChordInterval),
      lower' c =
        JainFirst.Pairwise.cobordismFixedBoundaryLower
          (JainFirst.Floer.PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock' c))
          (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
            (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
  (hUpper' :
    ∀ (c : JainFirst.Floer.ChordInterval),
      upper' c =
        JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
          (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s)),
  clock JainFirst.Floer.chordStart = clock' JainFirst.Floer.chordStart →
    clock JainFirst.Floer.chordFinish = clock' JainFirst.Floer.chordFinish →
      (JainFirst.Unconditional.CrossBlock.pairArea (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding G φ edge P
              (JainFirst.Pairwise.contDiff_cylindricalTestProfile W.H (W.C + 1)))
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding edge hR s)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range G φ edge P
              (JainFirst.Pairwise.contDiff_cylindricalTestProfile W.H (W.C + 1)))
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range edge hR s)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian G φ edge P
              (JainFirst.Pairwise.contDiff_cylindricalTestProfile W.H (W.C + 1)))
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian edge hR s))
          (JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredClass W hclock u
              (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint))
              (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
              hLower hUpper -
            JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredClass W hclock' v
              (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint))
              (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
              hLower' hUpper') =
        2 * Real.pi *
          ↑(∑ e : E,
              (JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation G φ edge
                  (JainFirst.Floer.V4.chordTimeOneHomeomorph P
                    (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
                  (JainFirst.Floer.V4.chordTimeOneHomotopic P
                    (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
                  hR Fact.out s W.outgoingProfile)
                (JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredClass W hclock u
                    (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                      (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint))
                    (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                      (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
                    hLower hUpper -
                  JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredClass W hclock' v
                    (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                      (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint))
                    (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                      (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
                    hLower' hUpper')
                e)
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.actualUpperDegrees_sum

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperFrozenDegree`; kind: `theorem`; type fingerprint: `3679419434`.

Universe parameters: ``.

```lean
∀ {E : Type} [inst : Fintype E] [inst_1 : DecidableEq E] (edge : E) {R : ℝ} (hR : 0 < R) (s : Finset E)
  (hsmall : R < 1 / 8)
  (B : ↑((JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperPair edge hR s).singularHomology (↧ℤ) 2)),
  ∑ e : E,
      (CategoryTheory.ConcreteCategory.hom
          (JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperDegrees edge hR hsmall s))
        B e =
    (JainFirst.Pairwise.GraphTrace.cylindricalTraceHalfMaslov hR hsmall)
        ((CategoryTheory.ConcreteCategory.hom
            (TopPair.singularHomologyMap
              (JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperTraceProjection edge hR s) (↧ℤ) 2))
          B) +
      ∑ e : E,
        (CategoryTheory.ConcreteCategory.hom (JainFirst.Pairwise.GraphCoefficients.stageDegrees s))
          ((CategoryTheory.ConcreteCategory.hom
              (TopPair.singularHomologyMap
                (JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperRemainingPair edge hR s) (↧ℤ) 2))
            B)
          e
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphInclusion

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree`; kind: `definition`; type fingerprint: `2778107769`.

Universe parameters: ``.

```lean
{E : Type} →
  [Fintype E] →
    [DecidableEq E] →
      (edge : E) →
        (ℝ → ℝ) →
          C(JainFirst.Dart E → ↑JainFirst.UnitSphere,
            JainFirst.Pairwise.CobordismFixedBoundaryAmbient
              (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge → ↑JainFirst.UnitSphere))
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphInclusionPair

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree`; kind: `definition`; type fingerprint: `2431677538`.

Universe parameters: ``.

```lean
{V E : Type} →
  [inst : Fintype E] →
    [inst_1 : DecidableEq E] →
      (G : JainFirst.Graph V E) →
        (edge : E) →
          (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (JainFirst.Dart E))) →
            {profile : ℝ → ℝ} →
              JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexPair G P ⟶
                TopPair.ofSubset
                  (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
                    (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                      (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphInclusion_mem

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree`; kind: `theorem`; type fingerprint: `1719244967`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype E] [inst_1 : DecidableEq E] (G : JainFirst.Graph V E) (edge : E)
  (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (JainFirst.Dart E))) {profile : ℝ → ℝ}
  (x : ↑(JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)),
  (JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphInclusion edge profile) ↑x ∈
    JainFirst.Pairwise.cobordismFixedBoundaryLower profile
      (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
        (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint))
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphInclusion_mpullback

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree`; kind: `theorem`; type fingerprint: `2764254657`.

Universe parameters: ``.

```lean
∀ {E : Type} [inst : Fintype E] [inst_1 : DecidableEq E] (edge : E) {profile : ℝ → ℝ},
  TauCeti.mpullback (JainFirst.Floer.sphereProductModel (JainFirst.Dart E))
      (((modelWithCornersSelf ℝ ℂ).prod
            ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod
              (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod
        (JainFirst.Floer.sphereProductModel (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)))
      ⇑(JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphInclusion edge profile)
      ↑(JainFirst.Pairwise.GraphTrace.nativeLiftedCollarForm.prod
          (JainFirst.Floer.sphereProductForm (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge))) =
    ↑(JainFirst.Floer.sphereProductForm (JainFirst.Dart E))
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphInclusion_smooth

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree`; kind: `theorem`; type fingerprint: `2021148175`.

Universe parameters: ``.

```lean
∀ {E : Type} [inst : Fintype E] [inst_1 : DecidableEq E] (edge : E) {profile : ℝ → ℝ},
  ContMDiff (JainFirst.Floer.sphereProductModel (JainFirst.Dart E))
    (((modelWithCornersSelf ℝ ℂ).prod
          ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod
            (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod
      (JainFirst.Floer.sphereProductModel (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)))
    ↑⊤ ⇑(JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphInclusion edge profile)
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphProjectionPair

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree`; kind: `definition`; type fingerprint: `4128710136`.

Universe parameters: ``.

```lean
{V E : Type} →
  [inst : Fintype E] →
    [inst_1 : DecidableEq E] →
      (G : JainFirst.Graph V E) →
        (edge : E) →
          (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (JainFirst.Dart E))) →
            {profile : ℝ → ℝ} →
              TopPair.ofSubset
                  (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
                    (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                      (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint))) ⟶
                JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexPair G P
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphProjection_inclusion_homology

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree`; kind: `theorem`; type fingerprint: `1730715034`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype E] [inst_1 : DecidableEq E] (G : JainFirst.Graph V E) (edge : E)
  (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (JainFirst.Dart E))) {profile : ℝ → ℝ},
  ContDiff ℝ (↑⊤) profile →
    CategoryTheory.CategoryStruct.comp
        (TopPair.singularHomologyMap
          (JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphProjectionPair G edge P) (↧ℤ) 2)
        (TopPair.singularHomologyMap
          (JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphInclusionPair G edge P) (↧ℤ) 2) =
      CategoryTheory.CategoryStruct.id
        ((TopPair.ofSubset
              (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
                (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                  (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))).singularHomology
          (↧ℤ) 2)
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.movingEvaluation_lower_disc_eq_original

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree`; kind: `theorem`; type fingerprint: `1866945288`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype E] [inst_1 : DecidableEq E] (G : JainFirst.Graph V E)
  (φ : (v : V) → Fin 3 ≃ G.Incident v) (edge : E)
  (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (JainFirst.Dart E))) {profile : ℝ → ℝ} {R : ℝ}
  (hR : 0 < R) [inst_2 : Fact (R < 1 / 8)] (s : Finset E)
  (B :
    JainFirst.Floer.DiscClass
      (JainFirst.Floer.stripLabels
        (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
          (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
            (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
        (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
          (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
        false)),
  (JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation G φ edge
        (JainFirst.Floer.V4.chordTimeOneHomeomorph P
          (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
        (JainFirst.Floer.V4.chordTimeOneHomotopic P (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
        hR Fact.out s profile)
      ((CategoryTheory.ConcreteCategory.hom
          (JainFirst.PolygonClass.disc
            (JainFirst.Floer.stripLabels
              (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
                (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                  (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
              (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s)))
            false))
        B) =
    (JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexImageBrane G φ P).evaluate
      ((CategoryTheory.ConcreteCategory.hom
          (TopPair.singularHomologyMap
            (JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphProjectionPair G edge P) (↧ℤ) 2))
        B)
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairArea_eq_neg_two_pi_mul_originalExponent

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.Core`; kind: `theorem`; type fingerprint: `62158679`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq E] (G : JainFirst.Graph V E)
  (φ : (v : V) → Fin 3 ≃ G.Incident v) (edge : E)
  (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (JainFirst.Dart E))) {profile : ℝ → ℝ}
  (hprofile : ContDiff ℝ (↑⊤) profile) {R : ℝ} (hR : 0 < R) [inst_3 : Fact (R < 1 / 8)] (s : Finset E)
  (B :
    ↥(JainFirst.PolygonClass.boundary
          (JainFirst.Floer.stripLabels
            (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
              (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
            (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
              (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s)))).ker),
  (JainFirst.Unconditional.CrossBlock.pairArea (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding G φ edge P hprofile)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding edge hR s)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range G φ edge P hprofile)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range edge hR s)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian G φ edge P hprofile)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian edge hR s))
      ↑B =
    -(2 * Real.pi) *
      ↑(∑ e : E,
          (JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingExponent G φ edge
              (JainFirst.Floer.V4.chordTimeOneHomeomorph P
                (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
              (JainFirst.Floer.V4.chordTimeOneHomotopic P
                (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
              hR Fact.out s profile)
            (↑B) e)
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairArea_eq_two_pi_mul_originalDegree

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.Core`; kind: `theorem`; type fingerprint: `440290251`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq E] (G : JainFirst.Graph V E)
  (φ : (v : V) → Fin 3 ≃ G.Incident v) (edge : E)
  (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (JainFirst.Dart E))) {profile : ℝ → ℝ}
  (hprofile : ContDiff ℝ (↑⊤) profile) {R : ℝ} (hR : 0 < R) [inst_3 : Fact (R < 1 / 8)] (s : Finset E)
  (B :
    ↥(JainFirst.PolygonClass.boundary
          (JainFirst.Floer.stripLabels
            (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
              (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
            (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
              (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s)))).ker),
  (JainFirst.Unconditional.CrossBlock.pairArea (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding G φ edge P hprofile)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding edge hR s)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range G φ edge P hprofile)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range edge hR s)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian G φ edge P hprofile)
        (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian edge hR s))
      ↑B =
    2 * Real.pi *
      ↑(∑ e : E,
          (JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation G φ edge
              (JainFirst.Floer.V4.chordTimeOneHomeomorph P
                (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
              (JainFirst.Floer.V4.chordTimeOneHomotopic P
                (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
              hR Fact.out s profile)
            (↑B) e)
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairArea_sub_eq_two_pi_mul_originalDegree_sub

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.Core`; kind: `theorem`; type fingerprint: `452060552`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq E] (G : JainFirst.Graph V E)
  (φ : (v : V) → Fin 3 ≃ G.Incident v) (edge : E)
  (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (JainFirst.Dart E))) {profile : ℝ → ℝ}
  (hprofile : ContDiff ℝ (↑⊤) profile) {R : ℝ} (hR : 0 < R) [inst_3 : Fact (R < 1 / 8)] (s : Finset E)
  (A B :
    ↑(JainFirst.PolygonClass
        (↧(JainFirst.Pairwise.CobordismFixedBoundaryAmbient
            (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge → ↑JainFirst.UnitSphere)))
        (JainFirst.Floer.stripLabels
          (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
            (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
              (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
          (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
            (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))))),
  (JainFirst.PolygonClass.boundary
          (JainFirst.Floer.stripLabels
            (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
              (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
            (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
              (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))))
        A =
      (JainFirst.PolygonClass.boundary
          (JainFirst.Floer.stripLabels
            (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
              (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
            (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
              (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))))
        B →
    (JainFirst.Unconditional.CrossBlock.pairArea (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding G φ edge P hprofile)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding edge hR s)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range G φ edge P hprofile)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range edge hR s)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian G φ edge P hprofile)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian edge hR s))
          A -
        (JainFirst.Unconditional.CrossBlock.pairArea (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding G φ edge P hprofile)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding edge hR s)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range G φ edge P hprofile)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range edge hR s)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian G φ edge P hprofile)
            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian edge hR s))
          B =
      2 * Real.pi *
        ↑(∑ e : E,
            ((JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation G φ edge
                  (JainFirst.Floer.V4.chordTimeOneHomeomorph P
                    (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
                  (JainFirst.Floer.V4.chordTimeOneHomotopic P
                    (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
                  hR Fact.out s profile)
                A e -
              (JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation G φ edge
                  (JainFirst.Floer.V4.chordTimeOneHomeomorph P
                    (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
                  (JainFirst.Floer.V4.chordTimeOneHomotopic P
                    (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
                  hR Fact.out s profile)
                B e))
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairDiscArea_eq_two_pi_mul_originalDegree

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.Core`; kind: `theorem`; type fingerprint: `834592859`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq E] (G : JainFirst.Graph V E)
  (φ : (v : V) → Fin 3 ≃ G.Incident v) (edge : E)
  (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (JainFirst.Dart E))) {profile : ℝ → ℝ}
  (hprofile : ContDiff ℝ (↑⊤) profile) {R : ℝ} (hR : 0 < R) [inst_3 : Fact (R < 1 / 8)] (s : Finset E) (b : Bool)
  (B :
    JainFirst.Floer.DiscClass
      (JainFirst.Floer.stripLabels
        (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
          (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
            (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
        (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
          (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
        b)),
  JainFirst.Unconditional.CrossBlock.pairDiscArea (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding edge hR s)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range edge hR s)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian edge hR s) b B =
    2 * Real.pi *
      ↑(∑ e : E,
          (JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation G φ edge
              (JainFirst.Floer.V4.chordTimeOneHomeomorph P
                (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
              (JainFirst.Floer.V4.chordTimeOneHomotopic P
                (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
              hR Fact.out s profile)
            ((CategoryTheory.ConcreteCategory.hom
                (JainFirst.PolygonClass.disc
                  (JainFirst.Floer.stripLabels
                    (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
                      (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                        (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
                    (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                      (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s)))
                  b))
              B)
            e)
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairDiscArea_lowerGraphInclusion

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree`; kind: `theorem`; type fingerprint: `353725099`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq E] (G : JainFirst.Graph V E)
  (φ : (v : V) → Fin 3 ≃ G.Incident v) (edge : E)
  (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (JainFirst.Dart E))) {profile : ℝ → ℝ}
  (hprofile : ContDiff ℝ (↑⊤) profile) {R : ℝ} (hR : 0 < R) [inst_3 : Fact (R < 1 / 8)] (s : Finset E)
  (B :
    ↑((JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexPair G P).singularHomology (↧ℤ) 2)),
  JainFirst.Unconditional.CrossBlock.pairDiscArea (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding edge hR s)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range edge hR s)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian edge hR s) false
      ((CategoryTheory.ConcreteCategory.hom
          (TopPair.singularHomologyMap
            (JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphInclusionPair G edge P) (↧ℤ) 2))
        B) =
    (CategoryTheory.ConcreteCategory.hom
        (JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexSupportArea G φ P))
      B
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairDiscArea_lower_eq_original

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree`; kind: `theorem`; type fingerprint: `657513149`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq E] (G : JainFirst.Graph V E)
  (φ : (v : V) → Fin 3 ≃ G.Incident v) (edge : E)
  (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (JainFirst.Dart E))) {profile : ℝ → ℝ}
  (hprofile : ContDiff ℝ (↑⊤) profile) {R : ℝ} (hR : 0 < R) [inst_3 : Fact (R < 1 / 8)] (s : Finset E)
  (B :
    JainFirst.Floer.DiscClass
      (JainFirst.Floer.stripLabels
        (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
          (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
            (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
        (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
          (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
        false)),
  JainFirst.Unconditional.CrossBlock.pairDiscArea (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding edge hR s)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range edge hR s)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian edge hR s) false B =
    (CategoryTheory.ConcreteCategory.hom
        (JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexSupportArea G φ P))
      ((CategoryTheory.ConcreteCategory.hom
          (TopPair.singularHomologyMap
            (JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphProjectionPair G edge P) (↧ℤ) 2))
        B)
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairDiscArea_lower_eq_two_pi_mul_originalDegree

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree`; kind: `theorem`; type fingerprint: `1662686147`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq E] (G : JainFirst.Graph V E)
  (φ : (v : V) → Fin 3 ≃ G.Incident v) (edge : E)
  (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (JainFirst.Dart E))) {profile : ℝ → ℝ}
  (hprofile : ContDiff ℝ (↑⊤) profile) {R : ℝ} (hR : 0 < R) [inst_3 : Fact (R < 1 / 8)] (s : Finset E)
  (B :
    JainFirst.Floer.DiscClass
      (JainFirst.Floer.stripLabels
        (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
          (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
            (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
        (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
          (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
        false)),
  JainFirst.Unconditional.CrossBlock.pairDiscArea (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding edge hR s)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range edge hR s)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian edge hR s) false B =
    2 * Real.pi *
      ↑(∑ e : E,
          (JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation G φ edge
              (JainFirst.Floer.V4.chordTimeOneHomeomorph P
                (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
              (JainFirst.Floer.V4.chordTimeOneHomotopic P
                (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
              hR Fact.out s profile)
            ((CategoryTheory.ConcreteCategory.hom
                (JainFirst.PolygonClass.disc
                  (JainFirst.Floer.stripLabels
                    (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
                      (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                        (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
                    (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                      (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s)))
                  false))
              B)
            e)
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairDiscArea_upper_eq_trace_add_originalStage

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperArea`; kind: `theorem`; type fingerprint: `978024931`.

Universe parameters: ``.

```lean
∀ {E : Type} [inst : Fintype E] [inst_1 : DecidableEq E] (edge : E) {V : Type} [inst_2 : Fintype V]
  (G : JainFirst.Graph V E) (φ : (v : V) → Fin 3 ≃ G.Incident v)
  (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (JainFirst.Dart E))) {profile : ℝ → ℝ}
  (hprofile : ContDiff ℝ (↑⊤) profile) {R : ℝ} (hR : 0 < R) [inst_3 : Fact (R < 1 / 8)] (s : Finset E)
  (B :
    JainFirst.Floer.DiscClass
      (JainFirst.Floer.stripLabels
        (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
          (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
            (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
        (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
          (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
        true)),
  JainFirst.Unconditional.CrossBlock.pairDiscArea (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding edge hR s)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range edge hR s)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian edge hR s) true B =
    (CategoryTheory.ConcreteCategory.hom (JainFirst.Pairwise.GraphTrace.cylindricalTraceRelativeArea hR Fact.out))
        ((CategoryTheory.ConcreteCategory.hom
            (TopPair.singularHomologyMap
              (JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperTraceProjection edge hR s) (↧ℤ) 2))
          B) +
      (CategoryTheory.ConcreteCategory.hom
          (JainFirst.Pairwise.GraphCoefficients.NativeStageArea.nativeStageSupportArea s))
        ((CategoryTheory.ConcreteCategory.hom
            (TopPair.singularHomologyMap
              (JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperRemainingPair edge hR s) (↧ℤ) 2))
          B)
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairDiscArea_upper_eq_two_pi_mul_originalDegree

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperDegree`; kind: `theorem`; type fingerprint: `2491676551`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq E] (G : JainFirst.Graph V E)
  (φ : (v : V) → Fin 3 ≃ G.Incident v) (edge : E)
  (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (JainFirst.Dart E))) {profile : ℝ → ℝ}
  (hprofile : ContDiff ℝ (↑⊤) profile) {R : ℝ} (hR : 0 < R) [inst_3 : Fact (R < 1 / 8)] (s : Finset E)
  (B :
    JainFirst.Floer.DiscClass
      (JainFirst.Floer.stripLabels
        (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
          (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
            (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
        (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
          (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
        true)),
  JainFirst.Unconditional.CrossBlock.pairDiscArea (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding edge hR s)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range edge hR s)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian G φ edge P hprofile)
      (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian edge hR s) true B =
    2 * Real.pi *
      ↑(∑ e : E,
          (JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation G φ edge
              (JainFirst.Floer.V4.chordTimeOneHomeomorph P
                (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
              (JainFirst.Floer.V4.chordTimeOneHomotopic P
                (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
              hR Fact.out s profile)
            ((CategoryTheory.ConcreteCategory.hom
                (JainFirst.PolygonClass.disc
                  (JainFirst.Floer.stripLabels
                    (JainFirst.Pairwise.cobordismFixedBoundaryLower profile
                      (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                        (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
                    (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                      (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s)))
                  true))
              B)
            e)
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.retainedCappedWindow_area_eq_originalDegree

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.ActualClasses`; kind: `theorem`; type fingerprint: `1264404056`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq E] (G : JainFirst.Graph V E)
  (φ : (v : V) → Fin 3 ≃ G.Incident v) (edge : E)
  (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (JainFirst.Dart E))) {R : ℝ} (hR : 0 < R)
  [inst_3 : Fact (R < 1 / 8)] (s : Finset E) (W : JainFirst.Pairwise.NativeCylindricalTestWindow hR) {forward : Bool}
  {K K' :
    JainFirst.Floer.ContinuationData
      (JainFirst.Pairwise.NativeCylindricalEdgeFirst.edgeForm
        (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge))}
  {lower upper :
    JainFirst.Floer.ChordInterval →
      Set
        (JainFirst.Pairwise.CobordismFixedBoundaryAmbient
          (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge → ↑JainFirst.UnitSphere))}
  {input output :
    C(JainFirst.Floer.ChordInterval,
      JainFirst.Pairwise.CobordismFixedBoundaryAmbient
        (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge → ↑JainFirst.UnitSphere))}
  {u : JainFirst.Floer.ContinuationStrip K lower upper input output}
  {v : JainFirst.Floer.ContinuationStrip K' lower upper input output} {n : ℕ}
  {ψminus ψplus :
    PartialDiffeomorph
      (((modelWithCornersSelf ℝ ℂ).prod
            ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod
              (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod
        (JainFirst.Floer.sphereProductModel (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)))
      (modelWithCornersSelf ℝ (JainFirst.BoundaryCoordinates n))
      (JainFirst.Pairwise.CobordismFixedBoundaryAmbient
        (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge → ↑JainFirst.UnitSphere))
      (JainFirst.BoundaryCoordinates n) ↑⊤}
  (capsU :
    JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps W forward u
      (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
        (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint))
      (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
        (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
      ψminus ψplus)
  (capsV :
    JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps W forward v
      (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
        (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint))
      (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
        (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
      ψminus ψplus)
  (hLower :
    ∀ (c : JainFirst.Floer.ChordInterval),
      lower c =
        JainFirst.Pairwise.cobordismFixedBoundaryLower
          (JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingProfile W forward c)
          (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
            (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
  (hUpper :
    ∀ (c : JainFirst.Floer.ChordInterval),
      upper c =
        JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
          (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
  (hSewnU : JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.SewnReadbacks W capsU)
  (hSewnV : JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.SewnReadbacks W capsV)
  (Gminus :
    JainFirst.Unconditional.ContinuationCollaredClass.CenteredBoundaryGeometry ψminus
      (output JainFirst.Floer.chordStart) (lower JainFirst.Floer.chordStart) (upper JainFirst.Floer.chordStart))
  (Gplus :
    JainFirst.Unconditional.ContinuationCollaredClass.CenteredBoundaryGeometry ψplus (input JainFirst.Floer.chordStart)
      (lower JainFirst.Floer.chordFinish) (upper JainFirst.Floer.chordFinish)),
  (∀ (t : JainFirst.Floer.ChordInterval), output t = output JainFirst.Floer.chordStart) →
    (∀ (t : JainFirst.Floer.ChordInterval), input t = input JainFirst.Floer.chordStart) →
      ∃ (N : ℕ),
        ∀ j ≥ N,
          ∀ k ≥ N,
            (JainFirst.Unconditional.CrossBlock.pairArea
                  (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)
                  (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding G φ edge P
                    (JainFirst.Pairwise.contDiff_cylindricalTestProfile W.H (W.C + 1)))
                  (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding edge hR s)
                  (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range G φ edge P
                    (JainFirst.Pairwise.contDiff_cylindricalTestProfile W.H (W.C + 1)))
                  (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range edge hR s)
                  (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian G φ edge P
                    (JainFirst.Pairwise.contDiff_cylindricalTestProfile W.H (W.C + 1)))
                  (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian edge hR s))
                ((JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.cappedWindow W capsU
                      hLower hUpper hSewnU j).polygonClass -
                  (JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.cappedWindow W capsV
                      hLower hUpper hSewnV k).polygonClass) =
              2 * Real.pi *
                ↑(∑ e : E,
                    (JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation G φ edge
                        (JainFirst.Floer.V4.chordTimeOneHomeomorph P
                          (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
                        (JainFirst.Floer.V4.chordTimeOneHomotopic P
                          (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
                        hR Fact.out s W.outgoingProfile)
                      ((JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.cappedWindow W
                            capsU hLower hUpper hSewnU j).polygonClass -
                        (JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.cappedWindow W
                            capsV hLower hUpper hSewnV k).polygonClass)
                      e)
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.retainedRelativeCappedWindow_area_eq_originalDegree

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.ActualClasses`; kind: `theorem`; type fingerprint: `2276284143`.

Universe parameters: ``.

```lean
∀ {V E : Type} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq E] (G : JainFirst.Graph V E)
  (φ : (v : V) → Fin 3 ≃ G.Incident v) (edge : E)
  (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (JainFirst.Dart E))) {R : ℝ} (hR : 0 < R)
  [inst_3 : Fact (R < 1 / 8)] (s : Finset E) (W : JainFirst.Pairwise.NativeCylindricalTestWindow hR) {forward : Bool}
  {K K' :
    JainFirst.Floer.ContinuationData
      (JainFirst.Pairwise.NativeCylindricalEdgeFirst.edgeForm
        (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge))}
  {lower upper lower' upper' :
    JainFirst.Floer.ChordInterval →
      Set
        (JainFirst.Pairwise.CobordismFixedBoundaryAmbient
          (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge → ↑JainFirst.UnitSphere))}
  {input output :
    C(JainFirst.Floer.ChordInterval,
      JainFirst.Pairwise.CobordismFixedBoundaryAmbient
        (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge → ↑JainFirst.UnitSphere))}
  {u : JainFirst.Floer.ContinuationStrip K lower upper input output}
  {v : JainFirst.Floer.ContinuationStrip K' lower' upper' input output}
  {clock clock' : JainFirst.Floer.ChordInterval → ℝ} {cutMinus cutPlus cutMinus' cutPlus' : ℝ} {n : ℕ}
  {ψminus ψplus :
    PartialDiffeomorph
      (((modelWithCornersSelf ℝ ℂ).prod
            ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod
              (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod
        (JainFirst.Floer.sphereProductModel (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)))
      (modelWithCornersSelf ℝ (JainFirst.BoundaryCoordinates n))
      (JainFirst.Pairwise.CobordismFixedBoundaryAmbient
        (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge → ↑JainFirst.UnitSphere))
      (JainFirst.BoundaryCoordinates n) ↑⊤}
  (capsU :
    JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps W forward u
      (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
        (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint))
      (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
        (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
      ψminus ψplus (fun (r : ℝ) => clock (JainFirst.Floer.stripParameter r)) cutMinus cutPlus)
  (capsV :
    JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps W forward v
      (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
        (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint))
      (JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
        (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
      ψminus ψplus (fun (r : ℝ) => clock' (JainFirst.Floer.stripParameter r)) cutMinus' cutPlus'),
  Continuous clock →
    Continuous clock' →
      ∀ (hPhysicalClock : ContDiff ℝ ↑⊤ fun (r : ℝ) => clock (JainFirst.Floer.stripParameter r))
        (hPhysicalClock' : ContDiff ℝ ↑⊤ fun (r : ℝ) => clock' (JainFirst.Floer.stripParameter r)),
        clock JainFirst.Floer.chordStart =
            JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock forward
              JainFirst.Floer.chordStart →
          clock JainFirst.Floer.chordFinish =
              JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock forward
                JainFirst.Floer.chordStart →
            clock JainFirst.Floer.chordStart = clock' JainFirst.Floer.chordStart →
              clock JainFirst.Floer.chordFinish = clock' JainFirst.Floer.chordFinish →
                ∀
                  (hLower :
                    ∀ (c : JainFirst.Floer.ChordInterval),
                      lower c =
                        JainFirst.Pairwise.cobordismFixedBoundaryLower
                          (JainFirst.Floer.PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c))
                          (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                            (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
                  (hUpper :
                    ∀ (c : JainFirst.Floer.ChordInterval),
                      upper c =
                        JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                          (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
                  (hLower' :
                    ∀ (c : JainFirst.Floer.ChordInterval),
                      lower' c =
                        JainFirst.Pairwise.cobordismFixedBoundaryLower
                          (JainFirst.Floer.PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
                            (clock' c))
                          (JainFirst.Pairwise.NativeCylindricalGraph.compactSupport edge
                            (JainFirst.Floer.V4.chordFinalLower P G.vertexConstraint)))
                  (hUpper' :
                    ∀ (c : JainFirst.Floer.ChordInterval),
                      upper' c =
                        JainFirst.Pairwise.cobordismFixedBoundaryUpper hR
                          (JainFirst.Pairwise.NativeCylindricalGraph.remainingStage edge s))
                  (hSewnU :
                    JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.SewnReadbacks
                      W capsU)
                  (hSewnV :
                    JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.SewnReadbacks
                      W capsV),
                  (∀ r ≤ cutMinus,
                      clock (JainFirst.Floer.stripParameter r) =
                        JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock forward
                          JainFirst.Floer.chordStart) →
                    (∀ (r : ℝ),
                        cutPlus ≤ r →
                          clock (JainFirst.Floer.stripParameter r) =
                            JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock forward
                              JainFirst.Floer.chordStart) →
                      (∀ r ≤ cutMinus',
                          clock' (JainFirst.Floer.stripParameter r) =
                            JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock forward
                              JainFirst.Floer.chordStart) →
                        (∀ (r : ℝ),
                            cutPlus' ≤ r →
                              clock' (JainFirst.Floer.stripParameter r) =
                                JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock forward
                                  JainFirst.Floer.chordStart) →
                          ∀
                            (Gminus :
                              JainFirst.Unconditional.ContinuationCollaredClass.CenteredBoundaryGeometry ψminus
                                (output JainFirst.Floer.chordStart) (lower JainFirst.Floer.chordStart)
                                (upper JainFirst.Floer.chordStart))
                            (Gplus :
                              JainFirst.Unconditional.ContinuationCollaredClass.CenteredBoundaryGeometry ψplus
                                (input JainFirst.Floer.chordStart) (lower JainFirst.Floer.chordFinish)
                                (upper JainFirst.Floer.chordFinish)),
                            (∀ (t : JainFirst.Floer.ChordInterval), output t = output JainFirst.Floer.chordStart) →
                              (∀ (t : JainFirst.Floer.ChordInterval), input t = input JainFirst.Floer.chordStart) →
                                ∃ (N : ℕ),
                                  ∀ j ≥ N,
                                    ∀ k ≥ N,
                                      (JainFirst.Unconditional.CrossBlock.pairArea
                                            (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)
                                            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding G φ edge
                                              P (JainFirst.Pairwise.contDiff_cylindricalTestProfile W.H (W.C + 1)))
                                            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding edge hR
                                              s)
                                            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range G φ
                                              edge P (JainFirst.Pairwise.contDiff_cylindricalTestProfile W.H (W.C + 1)))
                                            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range
                                              edge hR s)
                                            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian
                                              G φ edge P
                                              (JainFirst.Pairwise.contDiff_cylindricalTestProfile W.H (W.C + 1)))
                                            (JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian
                                              edge hR s))
                                          ((JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.cappedWindow
                                                W capsU hPhysicalClock hLower hUpper hSewnU j).polygonClass -
                                            (JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.cappedWindow
                                                W capsV hPhysicalClock' hLower' hUpper' hSewnV k).polygonClass) =
                                        2 * Real.pi *
                                          ↑(∑ e : E,
                                              (JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation G
                                                  φ edge
                                                  (JainFirst.Floer.V4.chordTimeOneHomeomorph P
                                                    (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
                                                  (JainFirst.Floer.V4.chordTimeOneHomotopic P
                                                    (JainFirst.Floer.sphereProductForm_isSymplectic (JainFirst.Dart E)))
                                                  hR Fact.out s W.outgoingProfile)
                                                ((JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.cappedWindow
                                                      W capsU hPhysicalClock hLower hUpper hSewnU j).polygonClass -
                                                  (JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.cappedWindow
                                                      W capsV hPhysicalClock' hLower' hUpper' hSewnV k).polygonClass)
                                                e)
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.upperRemainingAssembly_mpullback

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperArea`; kind: `theorem`; type fingerprint: `1746966911`.

Universe parameters: ``.

```lean
∀ {E : Type} [inst : Fintype E] [inst_1 : DecidableEq E] (edge : E) (s : Finset E),
  TauCeti.mpullback
      (((modelWithCornersSelf ℝ ℂ).prod
            ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod
              (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod
        (JainFirst.Floer.sphereProductModel (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)))
      (JainFirst.Floer.sphereProductModel (JainFirst.Dart E))
      ⇑(JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperRemainingAssembly edge s)
      ↑(JainFirst.Floer.sphereProductForm (JainFirst.Dart E)) =
    TauCeti.mpullback
      (((modelWithCornersSelf ℝ ℂ).prod
            ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod
              (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod
        (JainFirst.Floer.sphereProductModel (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)))
      (JainFirst.Floer.sphereProductModel (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)) Prod.snd
      ↑(JainFirst.Floer.sphereProductForm (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge))
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.upperRemainingAssembly_smooth

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperArea`; kind: `theorem`; type fingerprint: `3246505037`.

Universe parameters: ``.

```lean
∀ {E : Type} [inst : Fintype E] [inst_1 : DecidableEq E] (edge : E) (s : Finset E),
  ContMDiff
    (((modelWithCornersSelf ℝ ℂ).prod
          ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod
            (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod
      (JainFirst.Floer.sphereProductModel (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge)))
    (JainFirst.Floer.sphereProductModel (JainFirst.Dart E)) ↑⊤
    ⇑(JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperRemainingAssembly edge s)
```

## JainFirst.Unconditional.ContinuationCollaredAreaDegree.upperRemainingPair_selected_degree_zero

Owner: `JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperFrozenDegree`; kind: `theorem`; type fingerprint: `2466066468`.

Universe parameters: ``.

```lean
∀ {E : Type} [inst : Fintype E] [inst_1 : DecidableEq E] (edge : E) {R : ℝ} (hR : 0 < R) (s : Finset E)
  (B : ↑((JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperPair edge hR s).singularHomology (↧ℤ) 2)),
  (CategoryTheory.ConcreteCategory.hom (JainFirst.Pairwise.GraphCoefficients.stageDegrees s))
      ((CategoryTheory.ConcreteCategory.hom
          (TopPair.singularHomologyMap
            (JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperRemainingPair edge hR s) (↧ℤ) 2))
        B)
      edge =
    0
```
