module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedGradient
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelativeGeometry

/-!
# Small energy for the retained original homotopy

The original retained branes supply the closed Lagrangian embeddings. The
already constructed common planar window supplies compact confinement for
every native solution. Applying the four-family theorem therefore leaves
no uniform local-chart, taming, gauge or confinement bound as an additional
hypothesis. The relative parameter pair is fixed before the constants.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open Floer Floer.V4 Analysis _root_.JainFirst.Pairwise Pairwise.GraphTrace
  Pairwise.CylindricalGraphBraneAttachment Pairwise.NativeCylindricalGraph
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeCylindricalOriginalEnds
  Pairwise.NativeCylindricalReindex Pairwise.NativeFloerConfinement
  Pairwise.GraphCoefficients.NativeVertexSupport Pairwise.NativeRelativeContinuationMoving
  Unconditional.ContinuationData Unconditional.CylindricalEndData
  Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) {s : Finset E} {p b : HilbertParameters}

local notation "RD" => RemainingDart edge
local notation "ι" => cobordismFixedBoundary_fullAmbientInclusion RD
local notation "form" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "Λ" => HilbertParameters

variable {forward : Bool}
  (Kfirst : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : Λ) (c : Λ × Λ)

/-- The original catalogue action: one threshold and derivative constant
for all nonnegative necks, all full native solutions between the original
complete chords, and every closed-strip point and allowed radius. -/
theorem retained_homotopy_small_energy :
    ∃ δ > 0, ∃ C ≥ 0, ∀ T ≥ 0,
      ∀ {input output : HamiltonianChord (retainedData hQ W p s b)
        (movingLowerTrack G edge hRef upper hUpper (NativeCylindricalAdmissible.bufferedWindow W)
          a forward chordStart)
        (upperBrane edge hR s).support}
        (u : ContinuationStrip
          (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
          (lowerTrack G edge hRef upper hUpper (NativeCylindricalAdmissible.bufferedWindow W)
            a forward T)
          (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
      ∀ ⦃z : ℝ × ℝ⦄ ⦃r : ℝ⦄, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in ball z r ∩ closedStrip,
        continuationDensity (translatedData Kfirst.family Ksecond.family bfirst bsecond T c) u.map q < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in ball z r ∩ closedStrip,
          continuationDensity (translatedData Kfirst.family Ksecond.family bfirst bsecond T c) u.map q) := by
  let Wb := NativeCylindricalAdmissible.bufferedWindow W
  let hf : SmoothTwoForm.IsNondegenerate form :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate
  let P := originalHeightData hRef upper hUpper a (∅,false)
  let L := lowerBrane G φ edge P (contDiff_cylindricalTestProfile Wb.H (Wb.C+1))
  let Up := upperBrane edge hR s
  let Qlower := compactSupport edge (originalMovedLower G hRef upper hUpper a)
  let _ : L.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : Up.model.Boundaryless := inferInstanceAs
    ((𝓘(ℝ, (ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold L.model ∞ L.carrier := lowerBrane_isManifold G φ edge P _
  let _ : IsManifold Up.model ∞ Up.carrier := upperBrane_isManifold edge hR s
  have hLo : hf.IsLagrangianEmbedding L.model L.embedding := lowerBrane_isLagrangian G φ edge P _
  have hUp : hf.IsLagrangianEmbedding Up.model Up.embedding := upperBrane_isLagrangian edge hR s
  have hclLo : IsClosed (range L.embedding) :=
    (lowerBrane_isProperMap G φ edge P (contDiff_cylindricalTestProfile Wb.H (Wb.C+1))).isClosedMap.isClosed_range
  have hclUp : IsClosed (range Up.embedding) := (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  have hRange : range L.embedding = cobordismFixedBoundaryLower Wb.outgoingProfile Qlower := by
    rw [show range L.embedding = L.support from rfl, lowerBrane_support]
    erw [← originalMovedLower_eq_finalLower G hRef upper hUpper a (∅,false)]
    rfl
  let K := cylindricalCompactPerturbationRegion edge Wb
  have hK : IsCompact K := isCompact_cylindricalCompactPerturbationRegion edge Wb
  obtain ⟨δ,hδ,C,hC,h⟩ := exists_original_translated_gradient Wb Qlower forward hf
    Kfirst.family Ksecond.family bfirst bsecond c hLo hUp hclLo hclUp hRange hK
  refine ⟨δ,hδ,C,hC,?_⟩
  intro T hT input output u z r hz hr hr4 hsmall
  exact h T hT u (fun q _ ↦
    translatedData_uniform_confinement hQ W Kfirst Ksecond bfirst bsecond hT c u _)
    hz hr hr4 hsmall

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
