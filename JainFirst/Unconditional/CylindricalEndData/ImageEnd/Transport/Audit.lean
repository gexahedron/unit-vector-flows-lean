module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.Image
public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Assembly

/-!
# Audit of package FT (agent `ift`)

One enforced axiom guard per public theorem of `ImageEnd/Transport/` (the standard three axioms only), and `example`s: the frozen statement `ImageFrameTransport` is proved with no
further hypothesis; with it, the action `ImageEndResidualRegularity` follows from the two remaining packages JC and RR;
the generic transport holds in both directions for an arbitrary strip datum on a compact symplectic manifold.
-/

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport

set_option autoImplicit false

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.braneData_tangentAt_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.braneData_tangentAt_congr

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.mfderiv_apply_congr_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.mfderiv_apply_congr_point

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.transportChart_frame_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.transportChart_frame_apply

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.transportChart_frame_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.transportChart_frame_symm_apply

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.transportChart_sectionRealized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.transportChart_sectionRealized

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.actualStripStateRegular_of_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.actualStripStateRegular_of_transport

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.braneData_tangentAt_iff_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.braneData_tangentAt_iff_exists

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.exists_mfderiv_comp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.exists_mfderiv_comp_iff

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.movedBrane_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.movedBrane_embedding

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.movedBrane_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.movedBrane_support

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.movedBrane_tangentAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.movedBrane_tangentAt_iff

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordFlow_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordFlow_injective

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.contMDiff_chordFlow_fromOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.contMDiff_chordFlow_fromOne

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.contMDiff_chordFlow_toOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.contMDiff_chordFlow_toOne

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.mdifferentiableAt_chordFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.mdifferentiableAt_chordFlow

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.stripMap_chordToFinalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.stripMap_chordToFinalMap

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordFinalFrameTransport_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordFinalFrameTransport_one

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordToFinalTransport_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordToFinalTransport_apply

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordToFinalTransport_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordToFinalTransport_one

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.injective_mfderiv_chordFlow_toOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.injective_mfderiv_chordFlow_toOne

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordFromFinalMap_stripResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordFromFinalMap_stripResidual

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordToFinalMap_stripResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordToFinalMap_stripResidual

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordToFinalTransport_normBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordToFinalTransport_normBound

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.actualStripStateRegular_of_finalFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.actualStripStateRegular_of_finalFrame

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.actualStripStateRegular_finalFrame_of_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.actualStripStateRegular_finalFrame_of_original

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.movedBrane_chordFlow_tangentAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.movedBrane_chordFlow_tangentAt_iff

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.actualStripStateRegular_of_finalFrame_moved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.actualStripStateRegular_of_finalFrame_moved

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.actualStripStateRegular_finalFrame_of_original_moved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.actualStripStateRegular_finalFrame_of_original_moved

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.mfderiv_apply_congr_fun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.mfderiv_apply_congr_fun

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordFrameNormBound_one_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordFrameNormBound_one_of_height

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordVectorField_imageSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.chordVectorField_imageSeed

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.imageEnd_chordFrameNormBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.imageEnd_chordFrameNormBound

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.embeddingBrane_imageLower_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.embeddingBrane_imageLower_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.embeddingBrane_imageUpper_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.embeddingBrane_imageUpper_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.imageLower_tangentAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.imageLower_tangentAt_iff

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.imageUpper_tangentAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.imageUpper_tangentAt_iff

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.imageFrameTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.imageFrameTransport

section GenericExamples

open Set TauCeti JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open scoped ContDiff Manifold

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] [I.Boundaryless] {form : SmoothTwoForm I M}
  (A : StripData form) (hω : form.IsSymplectic)
  {L₀ L₁ L₀' L₁' : Set M} {x y : HamiltonianChord A L₀ L₁}
  {x' y' : HamiltonianChord (chordFinalFrameData A hω) L₀' L₁'} {δ : ℝ}

/-- Final frame → original frame, for arbitrary branes and the brane moved by the time-one flow. -/
example (lower upper : BraneData I M) (hb : ∀ y, MDifferentiableAt lower.model I lower.embedding y)
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hK : ∃ K, 0 < K ∧ ChordFrameNormBound A hω K)
    (u : Strip A x y) (v : Strip (chordFinalFrameData A hω) x' y')
    (hv : v.map = chordToFinalMap A hω.isNondegenerate u.map)
    (hreg : ActualStripStateRegular (movedBrane lower (chordFlow A 0 1)) upper δ v) :
    ActualStripStateRegular lower upper δ u :=
  actualStripStateRegular_of_finalFrame_moved A hω lower upper hb hL₀ hL₁ hK u v hv hreg

/-- Original frame → final frame (the direction of the diagonal split transfer). -/
example (lower upper : BraneData I M) (hb : ∀ y, MDifferentiableAt lower.model I lower.embedding y)
    (hL₀' : chordFlow A 0 1 '' lower.support = L₀') (hL₁' : upper.support = L₁')
    (hK : ∃ K, 0 < K ∧ ChordFrameNormBound A hω K)
    (u : Strip A x y) (v : Strip (chordFinalFrameData A hω) x' y')
    (hv : v.map = chordToFinalMap A hω.isNondegenerate u.map)
    (hreg : ActualStripStateRegular lower upper δ u) :
    ActualStripStateRegular (movedBrane lower (chordFlow A 0 1)) upper δ v :=
  actualStripStateRegular_finalFrame_of_original_moved A hω lower upper hb hL₀' hL₁' hK u v hv hreg

end GenericExamples

section ImageExamples

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.CylindricalEndData.ImageEnd

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

/-- Package FT, closed: the frozen statement holds with no further hypothesis. -/
example : ImageFrameTransport G φ edge hR := imageFrameTransport G φ edge hR

/-- With FT closed, the action follows from the two remaining packages JC and RR. -/
example (hJC : ImageJointCentres G φ edge hR) (hRR : ImageFinalResidual G φ edge hR) :
    ImageEndResidualRegularity G φ edge hR :=
  imageEndResidualRegularity_of_packages G φ edge hR hJC hRR (imageFrameTransport G φ edge hR)

end ImageExamples

end JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport
